"""Check a built catalog offline. Run from any directory with standard Python 3.9+."""
from collections import Counter, defaultdict
import argparse
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
from urllib.parse import urljoin, urlsplit, unquote
from xml.etree import ElementTree
from zipfile import ZipFile

from build_catalog import ROOT, SITE, OUT, ZIP, base_url, path, slug, title
from site_assets import read_manifest, checked


class Document(HTMLParser):
    def __init__(self, p):
        super().__init__()
        self.links, self.ids, self.meta = [], set(), defaultdict(list)
        self.counts = Counter()
        self.canonical = None
        self.ld = None
        self.json_script = False
        self.filename = p
        self.feed(p.read_text(encoding='utf-8'))
        self.close()

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        self.counts[tag] += 1
        if 'id' in a:
            assert a['id'] not in self.ids, (self.filename, a['id'])
            self.ids.add(a['id'])
        if tag == 'meta' and 'name' in a:
            self.meta[a['name']].append(a['content'])
        if tag == 'script':
            assert not a.get('src')
            self.json_script = a.get('type') == 'application/ld+json'
            assert self.json_script or self.filename.name == 'explore.html'
        if tag == 'link' and a.get('rel') == 'canonical':
            assert self.canonical is None
            self.canonical = a['href']
        elif 'href' in a:
            self.links.append(a['href'])

    def handle_endtag(self, tag):
        if tag == 'script':
            self.json_script = False

    def handle_data(self, data):
        if self.json_script:
            self.ld = json.loads(data)


def check(out, base):
    documents = {p: Document(p) for p in out.rglob('*.html')}
    files = read_manifest(out)
    assert set(files) == {p.relative_to(out).as_posix() for p in out.rglob('*')
                          if p.is_file() and p != out/'SHA256SUMS'}
    for name, digest in files.items():
        checked(out, name, digest)
    for name, digest in read_manifest(out/'hooley').items():
        checked(out/'hooley',name,digest)
    for p, doc in documents.items():
        url = base + p.relative_to(out).as_posix().removesuffix('index.html')
        if p.name != 'explore.html':
            assert doc.canonical == url and doc.counts['h1'] == 1, p
        for ref in doc.links:
            full = urljoin(url, ref)
            if not full.startswith(base):
                assert urlsplit(ref).scheme == 'https', (p,ref)
                if base != SITE:
                    assert not full.startswith(SITE), (p,ref)
                continue
            split = urlsplit(full[len(base):])
            dest = out / unquote(split.path)
            if dest.is_dir():
                dest = dest/'index.html'
            assert dest.is_file(), (p,ref,dest)
            if split.fragment:
                assert unquote(split.fragment) in documents[dest].ids, (p,ref,dest)
    sitemap = ElementTree.parse(out/'sitemap.xml')
    urls = [e.text for e in sitemap.iter('{http://www.sitemaps.org/schemas/sitemap/0.9}loc')]
    data = json.loads((out/'index.json').read_text(encoding='utf-8'))
    dois = [e['doi'] for e in data if e.get('doi')]
    assert len(dois) == len(set(dois))
    assert len(urls) == len(set(urls)) == 1 + len(data)
    assert set(urls) == {base, *(e['url'] for e in data)}
    if base == SITE:
        assert (out/'index.json').read_bytes() == (ROOT/'papers/index.json').read_bytes()
    with ZipFile(out/ZIP) as archive:
        assert archive.testzip() is None
        archive_files = archive.namelist()
        assert all(n.startswith('research/') and '..' not in n.split('/') and
                   not n.startswith(('research/docs/','research/.git/')) for n in archive_files)
        rows = archive.read('research/SHA256SUMS').decode().splitlines()
        assert len(rows) + 1 == len(set(archive_files)) == len(archive_files)
        for row in rows:
            assert sha256(archive.read('research/'+row[66:])).hexdigest() == row[:64], row
        for e in data:
            folder = out / slug(e)
            doc = documents[folder/'index.html']
            assert slug(e)+'/' in documents[out/'index.html'].links
            assert doc.ld['name'] == title(e) and doc.ld['url'] == e['url']
            assert doc.ld['description'] == e['summary']
            for field in ('scope', 'sources', 'declarations', 'instructions'):
                assert field in e, (e['id'], field)
            if e.get('hosting') == 'zenodo':
                guide = archive.read('research/' + path(e['instructions'])).decode()
                assert '### '+e['id']+'\n' in guide and e['doi_url'] in guide
                assert e['doi_url'] == 'https://doi.org/' + e['doi']
                assert e['doi_url'] in doc.links and e['doi_url'] in documents[out/'index.html'].links
                assert doc.ld['identifier'] == e['doi_url'] and e['citation']['title'] == e['title']
                assert 'verification.txt' not in doc.links and '#verify' not in doc.links
            else:
                for src in [e['instructions'], *e['sources']]:
                    assert archive.read('research/'+path(src)) == (ROOT/path(src)).read_bytes()
                assert (folder/'verification.txt').read_bytes() == (ROOT/path(e['instructions'])).read_bytes()
            if e.get('pdf'):
                local = e['pdf_url'].removeprefix(e['url'])
                assert '/' not in local and local in doc.links
                assert (folder/local).read_bytes() == (ROOT/path(e['pdf'])).read_bytes()
                assert doc.meta['citation_pdf_url'] == [e['pdf_url']]
                assert doc.ld['encoding']['contentUrl'] == e['pdf_url']
            if 'hexagon' in e:
                assert e['hexagon']['url'] in doc.links
                assert doc.ld['sameAs'] == ([e['doi_url']] if 'doi' in e else []) + [e['hexagon']['url']]
            if 'citation' not in e:
                assert not doc.meta['citation_author'] and 'author' not in doc.ld
                continue
            c=e['citation']
            assert c['date'] == e['date'] == doc.ld['datePublished']
            assert doc.meta['citation_publication_date'] == [e['date'].replace('-', '/')]
            assert doc.meta['citation_title'] == [c['title']]
            assert doc.meta['citation_author'] == c['authors']
            assert doc.meta['citation_abstract_html_url'] == [e['url']]
            assert doc.meta['citation_doi'] == ([e['doi']] if e.get('doi') else [])
            refs = e.get('references',[])
            assert len(doc.meta['citation_reference']) == len({r.get('doi') or r['url'] for r in refs}) == len(refs)
            assert [r['url'] for r in doc.ld.get('citation',[])] == ['https://doi.org/'+r['doi'] if 'doi' in r else r['url'] for r in refs]
            for ref, citation in zip(refs,doc.meta['citation_reference']):
                assert (ref.get('doi') or ref['url']) in citation and ref['title'] in citation
            csl, = json.loads((folder/'cite.csl.json').read_text(encoding='utf-8'))
            assert csl['title'] == c['title'] and csl.get('DOI') == e.get('doi')
            assert csl['URL'] == e.get('doi_url',e['url'])
            for ext in ['bib','ris']:
                assert csl['URL'] in (folder/('cite.'+ext)).read_text(encoding='utf-8')
    with ZipFile(out/'hooley/hooley-sources.zip') as proof:
        assert len([n for n in proof.namelist() if n.endswith('.lean')]) == 109
        assert proof.read('hooley/paper/hooley.pdf') == (out/'hooley/hooley.pdf').read_bytes()
        for n in proof.namelist():
            if not n.endswith('/'):
                assert proof.read(n) == (ROOT/'papers'/n).read_bytes()
    main = documents[out/'hooley/index.html']
    assert 'correction' in main.ids and 'ref-YoonII' in main.ids
    assert 'https://doi.org/10.5281/zenodo.25763504' in main.links
    assert 'Preprint, version 1.0.2' in (out/'hooley/cite.bib').read_text()
    assert 'ref-GS' in main.ids and 'Gounder and Schmidt' in main.ld['abstract']
    assert main.ld['version'] == '1.0.2'
    assert main.meta['citation_doi'] == ['10.5281/zenodo.25891183']
    assert 'https://doi.org/10.5281/zenodo.25891183' in main.ld['sameAs']
    assert 'https://hexagonmath.org/2612.11190v3' in main.ld['sameAs']
    assert 'https://hexagonmath.org/2612.11190v2' in main.links
    assert 'https://hexagonmath.org/2612.11190v1' in main.links
    assert 'https://doi.org/10.5281/zenodo.25751587' in main.links
    assert 'Proposition 4.5(a)' in main.ld['abstract']
    assert 'https://doi.org/10.5281/zenodo.25510714' in main.links
    assert 'https://hexagonmath.org/pdf/2612.10832v1#page=33' in main.links
    assert len(main.meta['citation_reference']) == 9
    for note in ('hooley-lower', 'hooley-upper'):
        assert '../hooley/#prior-work' in documents[out/note/'index.html'].links
    assert 'prior-work' in main.ids and 'https://github.com/Kohze/erdos-hooley-delta-moments/releases/tag/v1.0.0' in main.links
    assert any('Robin Gounder' in v and 'Samuel Schmidt' in v for v in main.meta['citation_reference'])
    assert main.counts['math'] == main.counts['annotation'] == 466
    assert len([v for v in main.ids if v.startswith('eq:')]) == 19
    assert len([v for v in main.ids if v.startswith('ref-')]) == 9
    assert len([i for i in documents[out/'hooley/proof.html'].ids if i.startswith('file-')]) == 110
    print('OK',base,len(files),'files,',len(data),'entries,',
          sum('citation' in e for e in data),'citable,',sum('pdf' in e for e in data),'PDFs,',
          sum(len(e.get('references',[])) for e in data),'references,',
          sum(len(p.links) for p in documents.values()),'links inspected')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=OUT)
    parser.add_argument('--base-url', type=base_url, default=SITE)
    args = parser.parse_args()
    check(args.out.resolve(), args.base_url)
