"""Build the static research directory from papers/index.json (Python 3.9+)."""
from pathlib import Path
from html import escape as esc
import argparse
from datetime import date
from hashlib import sha256
import json
import re
from urllib.parse import urlsplit

from site_assets import bundle, proof_view
from site_metadata import FORMATS, citations, full_name, tags, reference_url

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'docs'
SITE = 'https://scottleibrand.github.io/squarefree-remainders/'
GH = 'https://github.com/scottleibrand/squarefree-remainders'
SNAP = '94caf5269f15fbc85d3edae981dc1185a9cc13fd'
groups = {
    'Erdős problem 11 and powers of two': 'search upper-bounds window-costs horizon law spacing towell windows transfer omissions classes cost orders issue11 model covers-257 two-power-covers six-seven',
    'Concentration of divisors': 'three-close-divisors close-divisors hooley hooley-lower hooley-upper price-trees',
    'Squarefree correlations and sieve methods': 'uniform progressions tuples property-q coverings retention squarefree-digits prime-failures prime-patterns',
    'Distinct and shifted-prime coverings': 'sharp grid273 smooth chen odd-gaps',
    'Discrete geometry and scheduling': 'rulers radar aachen vector-sum-intersection',
    'Incomplete observations and diagnostic information': 'joint-counts reliability groceries feedback binary menu plural-probes',
    'Streaming algorithms and coding': 'threshold-memory missing-label missing-short missing-memory missing-codes sparse-sets',
}
quick = {
    'radar': 'Run bash replay.sh in applications/radar with Lean and Mathlib 4.35.0 and Python 3.10 or later. The script rebuilds eleven modules and compares the finite checks.',
    'aachen': 'Start with Five-lines.md for the printed timetable or Verification.md for the Java instance. Run the checks from applications/aachen using Python 3.12 with assertions enabled.',
    'transfer': 'Verify SHA256SUMS in papers/erdos-transfer. Extract EndCounts.zip into a clean directory and run bash replay.sh inside EndCounts with Lean 4.35.0. The archive includes the dependencies.',
    'tuples': 'With Lean and Mathlib 4.35.0, run lake env lean -j3 -DwarningAsError=true Standalone.lean in the project. The file includes the question and proof.',
    'rulers': 'Use the pinned Lake project in papers/sparse-rulers. Start with Grid.lean for the finite bounds, then Limits.lean for the limit as dimension grows.',
}
extras = {'aachen':['Five-lines.md','audit.txt'], 'radar':['replay.sh','replay.txt'],
          'transfer':['EndCounts.zip','EndClean.txt'], 'rulers':['audit.log'], 'tuples':['TupleQuestion.lean']}

HOOL_SNAPSHOT = '38979314a307fc01e022487a28d056201c8e42a6'
ZIP = 'research-sources.zip'


def path(name):
    p = (ROOT / 'papers' / name.split('#')[0]).resolve()
    if not p.is_file():
        raise ValueError(f'Missing source {p}')
    return p.relative_to(ROOT).as_posix()


def link(url, label):
    return f'<a href="{esc(url)}">{esc(label)}</a>'


def write(folder, name, content):
    p = folder / name
    p.parent.mkdir(parents=True, exist_ok=True)
    if isinstance(content, bytes):
        p.write_bytes(content)
    else:
        p.write_bytes(content.encode('utf-8'))


def hashes(folder, names):
    return ''.join(sha256((folder / name).read_bytes()).hexdigest() + '  ' + name + '\n'
                   for name in names)


def page(url, title, description, body, metadata='', prefix='../', kind='article'):
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)} · Research notes</title>
<meta name="description" content="{esc(description)}">
<meta property="og:type" content="{kind}">
<meta property="og:title" content="{esc(title)}">
<meta property="og:description" content="{esc(description)}">
<meta property="og:url" content="{esc(url)}">
{metadata}<link rel="canonical" href="{esc(url)}">
<link rel="stylesheet" href="{prefix}style.css"></head>
<body id="top"><a class="skip" href="#content">Skip to content</a>
<header>{link(prefix, 'Research notes')}<nav>{link(prefix+'index.json', 'Catalog JSON')} {link(GH, 'GitHub')}</nav></header>
<main id="content">{body}</main>
<footer><nav>{link('#top','Back to top')} {link(prefix+ZIP,'Research archive')} {link(prefix+'SHA256SUMS', 'Checksums')} {link(GH+'/blob/main/REUSE.md','Reuse guide')}</nav>
<p>Research directed by Scott Leibrand. OpenAI Codex developed the mathematics and wrote the proofs. See each project for verification scope and licensing.</p></footer>
</body></html>
'''


def items(lines):
    return '<ul>' + ''.join('<li>' + line + '</li>' for line in lines) + '</ul>'


def slug(e):
    return e['url'].rstrip('/').rsplit('/', 1)[-1]


def title(e):
    return e.get('citation', e)['title']


def author_line(e):
    parts = []
    if 'citation' in e:
        names = ', '.join(full_name(a) for a in e['citation']['authors'])
        parts.append(('Research direction · ' if e['id'] == 'hooley' else '') + esc(names))
    if 'date' in e:
        day = date.fromisoformat(e['date'])
        parts.append(f'<time datetime="{day}">{day.day} {day:%B %Y}</time>')
    if 'version' in e:
        parts.append('Version ' + esc(e['version']))
    if e.get('doi'):
        parts.append(link(e['doi_url'],e['doi']))
    if e.get('hexagon'):
        parts.append(link(e['hexagon']['url'], 'Hexagon v' + e['hexagon']['identifier'].rsplit('v', 1)[1]))
    return '<p class="byline">' + ' · '.join(parts) + '</p>' if parts else ''


def verification(e, guide, files):
    key = e['id']
    directory = guide.rpartition('/')[0]
    body = '<section id="verify"><h2>Verification and reuse</h2>'
    if key == 'hooley':
        body += '''<p>Lean 4.35.0 checks the arithmetic limit and the probability formula.
The clean build covers 109 modules. Nanoda separately checked the exported dependencies of
25 selected declarations. These checks leave the interpretation of the definitions and the
comparison with earlier work to readers.</p>
<p>Extract <a href="hooley-sources.zip">the published ZIP</a> and change to its
<code>hooley</code> directory. With Python 3.10 or later, elan and the pinned Mathlib dependency, run</p>
<pre tabindex="0"><code>sha256sum -c MANIFEST.sha256
lake update
lake exe cache get
lake env python3 replay.py -j 2</code></pre>
<p><a href="proof.html#Hooley.statement">Standalone statement</a> ·
<a href="proof.html#Hooley.second_moment">Main theorem</a> ·
<a href="proof.html#Hooley.distribution">Random model</a> ·
<a href="SHA256SUMS">PDF and ZIP checksums</a></p>'''
        body += '<p>' + link(GH+'/tree/'+HOOL_SNAPSHOT+'/papers/hooley', 'Published source snapshot')
        body += ' · ' + link('proof.html#Hooley.rms_unit', 'Separate root mean square check') + '</p>'
    if e.get('hexagon') and key == 'hooley':
        cross = e['hexagon']
        body += ('<p>The paper and proof archive on this site and Zenodo use Apache 2.0. '
                 + link(cross['url'], cross['identifier']) + ' uses the nonexclusive '
                 + esc(cross['license']) + ' distribution license and includes the paper, '
                 'TeX sources and standalone Lean statement. Use the '
                 + link('hooley-sources.zip', 'source ZIP') + ' for the 109-module proof.</p>')
    if key in quick:
        body += '<p>' + esc(quick[key]) + '</p>'
    body += '<p>' + link('verification.txt', 'Local guide (text)') + ' · '
    body += link(GH+'/blob/main/'+guide, 'Guide on GitHub') + ' · '
    body += link(GH+'/tree/main/'+directory if directory else GH, 'Source directory') + '</p>'
    body += ('<p>For an offline copy, extract the ' + link('../'+ZIP, 'full research archive')
             + ' and start at <code>research/' + esc(guide) + '</code>. '
             'Individual checks may need external toolchains or data.</p>')
    if key in quick:
        body += '<p>' + link(GH+'/tree/'+SNAP+'/'+directory, 'Source snapshot for the note') + '</p>'
    if files:
        body += '<details><summary>Individual source files</summary>'
        body += items(link(GH+'/blob/main/'+s, s) for s in files) + '</details>'
    if e['declarations']:
        body += '<details><summary>Lean declarations</summary>' + items(
            '<code>' + (link('proof.html#'+d,d) if key == 'hooley' else esc(d)) + '</code>'
            for d in e['declarations']) + '</details>'
    return body + '</section>'


def hooley(folder, e):
    fragment = (ROOT / path(e['full_text'])).read_text(encoding='utf-8')
    proof = proof_view(fragment, e['declarations'])
    proof_title = 'Lean sources for the Erdős–Hooley second moment'
    write(folder, 'proof.html', page(e['url']+'proof.html', proof_title,
          'Standalone statement, proofs and links to the corresponding steps of the paper.',
          '<p class="eyebrow">'+link('./', 'Return to the paper')+'</p><h1>'+proof_title+'</h1>'+proof,
          '<meta name="robots" content="noindex,follow">\n'))
    heads = re.findall(r'<h2[^>]* id="([^"]+)">([^<]+)</h2>', fragment)
    contents = items([link('#'+h,t) for h,t in heads] + [link('#references','References'),
                      link('#verify','Verification and reuse')])
    return ('''<aside class="example"><h2>What does the window count?</h2>
<p>Take the six divisors of 12. A window of width 1 on the natural log scale can cover
2, 3 and 4 because 4/2 is less than <i>e</i>. Every four consecutive divisors span
a ratio of at least 3. The best count is 3, so 12 contributes 9 to the sum.
Each integer gets its own best window.</p>
<p>Doubling a fixed width multiplies the leading term by four. The decimal
0.37672738274 is a lower bound for the constant. Its numerical value remains open.</p></aside>
<p class="byline">On narrow screens, scroll sideways within long formulas.</p>
<details class="contents"><summary>Contents</summary>''' + contents + '</details>' + fragment)


def publish(out, e, entries, topic, archive):
    folder = out / slug(e)
    key = e['id']
    external = e.get('hosting') == 'zenodo'
    if not external:
        guide = path(e['instructions'])
        files = list(dict.fromkeys([path(s) for s in e['sources']] +
                     [path(str(Path(e['instructions']).parent/x)) for x in extras.get(key,[])]))
        if not {guide, *files} <= archive:
            raise ValueError(f'Missing project files for {key}')
        write(folder, 'verification.txt', (ROOT / guide).read_bytes())
    body = f'<p class="eyebrow">{esc(topic)}</p><h1>{esc(title(e))}</h1>'
    if key == 'hooley':
        body += ('<p class="credit"><strong>OpenAI Codex (GPT-6.3 Astra)</strong> identified the '
                 'question, developed the mathematics, wrote the Lean proofs and manuscript, '
                 'and ran the automated reviews. Scott Leibrand directed the research and accepts '
                 'responsibility for the publication. There has been no human peer review.</p>')
    if key in ('hooley-lower', 'hooley-upper'):
        body += ('<aside><strong>Additional context · 2 January 2027</strong><p>'
                 + link('https://github.com/Kohze/erdos-hooley-delta-moments/releases/tag/v1.0.0',
                        'Gounder and Schmidt, Theorems 1–2')
                 + ' also give the second-moment formula whose constant is estimated here. '
                 'See the ' + link('../hooley/#prior-work', 'attribution update') + '.</p></aside>')
    if 'correction' in e:
        c = e['correction']
        if 'addendum' in c:
            add = c['addendum']
            body += ('<aside id="prior-work"><strong>Additional prior work · '
                     + date.fromisoformat(add['date']).strftime('%d %B %Y') + '</strong><p>'
                     + link(add['url'], 'Robin Gounder and Samuel Schmidt, Theorems 1–2')
                     + ' (15 December 2026) also give the unit-width second moment and its '
                     'leading constant, with extensions to shrinking windows. Both December '
                     'editions missed this reference. We claim no priority for the asymptotic. '
                     'Version 1.0.2 updates the abstract, prior work and references. '
                     'The Lean proof is unchanged. Previous edition · '
                     + link(c['edition_101']['zenodo'], 'Zenodo 1.0.1') + ' · '
                     + link(c['edition_101']['hexagon'], 'Hexagon v2') + '</p></aside>')
        body += ('<aside id="correction"><strong>Correction · '
                 + date.fromisoformat(c['date']).strftime('%d %B %Y') + '</strong><p>'
                 + esc(c['statement']) + ' See ' + link(c['locator'], 'Paper II, Proposition 4.5(a), p. 33')
                 + ' in the ' + link('https://doi.org/'+c['doi'], '22 December preprint')
                 + '. All 109 Lean modules are unchanged. '
                 + link(e['previous_edition']['url'], 'First Zenodo edition')
                 + ' · ' + link(e['previous_edition']['hexagon_url'], 'First Hexagon edition')
                 + ' · ' + link(GH+'/tree/'+e['previous_edition']['snapshot']+'/papers/hooley',
                                'Original source snapshot') + '</p></aside>')
    body += author_line(e)
    actions = []
    if key == 'hooley':
        actions.append(link('#abstract', 'Read paper'))
    if e.get('pdf'):
        local_pdf = e['pdf_url'].removeprefix(e['url'])
        if not re.fullmatch('[a-z-]+[.]pdf', local_pdf):
            raise ValueError(f'PDF must sit next to its landing page: {key}')
        write(folder, local_pdf, (ROOT / path(e['pdf'])).read_bytes())
        actions.append(link(local_pdf, 'PDF'))
    if key == 'hooley':
        write(folder, 'hooley-sources.zip', (ROOT / path(e['archive'])).read_bytes())
        write(folder, 'SHA256SUMS', hashes(folder, [local_pdf, 'hooley-sources.zip']))
        actions += [link('proof.html', 'Lean proof'), link('hooley-sources.zip','Source ZIP')]
    elif e.get('archive') and e.get('archive_url'):
        archive_name = Path(e['archive']).name
        write(folder, archive_name, (ROOT / path(e['archive'])).read_bytes())
        write(folder, 'SHA256SUMS', hashes(folder, [local_pdf, archive_name]))
        actions.append(link(archive_name, 'Verification archive'))
        actions.append(link('SHA256SUMS', 'Checksums'))
    elif key == 'horizon':
        demo = (ROOT / guide).with_name('spare-tries.html').read_text(encoding='utf-8')
        write(folder, 'explore.html', demo.replace('href="'+SITE+'"', 'href="../"'))
        actions.append(link('explore.html', 'Explore the interactive graph'))
    if external:
        actions.append(link(e['doi_url'], 'Paper and files on Zenodo'))
    elif key != 'hooley':
        actions.append(link(GH+'/blob/main/'+guide, 'Read on GitHub'))
        if e.get('release'):
            actions.append(link(e['release'], 'Release'))
    if not external:
        actions.append(link('#verify','Verify'))
    if 'citation' in e:
        actions.append(link('#cite','Cite'))
    body += '<nav aria-label="Paper links" class="actions">' + ''.join(actions) + '</nav>'
    if key == 'hooley':
        body += hooley(folder, e)
    else:
        body += '<p class="lead">' + esc(e['summary']) + '</p>'
        if e.get('research_credit'):
            body += '<p class="credit">' + esc(e['research_credit']) + '</p>'
        if not external:
            body += '<h2>Scope</h2><p>' + esc(e['scope']) + '</p>'
        if key == 'chen':
            body += '<p>' + link('https://arxiv.org/pdf/2610.35139v1#page=18', 'Chen’s Problem 6.3') + '</p>'
        if key == 'radar':
            body += '<p>We study the codebook bounds in Section 4 under the coverage condition in equation (5) of the paper below.</p>'
        if e.get('references'):
            body += '<h2>Selected references</h2>' + items(
                esc(', '.join(r['authors'])) + '. ' + link(reference_url(r),r['title'])
                + (' · '+link('https://doi.org/'+r['preprint'], 'arXiv') if r.get('preprint') else '')
                for r in e['references'])
    if 'citation' in e:
        for extension, text in citations(e).items():
            write(folder, 'cite.'+extension, text)
        body += '<section id="cite"><h2>Cite this ' + ('preprint' if 'doi' in e or 'concept_doi' in e else 'note') + '</h2>'
        body += '<p>' + esc(' and '.join(full_name(a) for a in e['citation']['authors']))
        body += ' (' + e['date'][:4] + '). <i>' + esc(title(e)) + '</i>. '
        if e.get('version'):
            body += 'Version ' + esc(e['version']) + '. '
        url = e.get('doi_url', e['url'])
        body += link(url,url) + '</p><p>' + ' · '.join(
            link('cite.'+ext,label) for ext,label in FORMATS) + '</p></section>'
    if not external:
        body += verification(e,guide,files)
    if e['related']:
        body += '<h2>Related results</h2>' + items(
            link('../'+slug(entries[i])+'/', entries[i]['title']) for i in e['related'])
    write(folder, 'index.html', page(e['url'], title(e), e['summary'], body, tags(e)))


def build(out, base):
    source = (ROOT / 'papers/index.json').read_text(encoding='utf-8')
    raw = json.loads(source)
    for e in raw:
        if not re.fullmatch(r'[a-z0-9-]+',slug(e)) or e['url'] != SITE+slug(e)+'/':
            raise ValueError('Invalid permanent URL')
        for k in ('url','pdf_url','archive_url'):
            if k in e:
                e[k] = base + e[k].removeprefix(SITE)
    entries = {e['id']: e for e in raw}
    if (sorted(' '.join(groups.values()).split()) != sorted(entries)
            or len(raw) != len(entries) or len({slug(e) for e in raw}) != len(raw)):
        raise ValueError('Catalog and navigation disagree')
    out.mkdir(parents=True, exist_ok=True)
    write(out,'.nojekyll',b'')
    write(out,'style.css',(ROOT / 'papers/site/style.css').read_bytes())
    write(out,'index.json',json.dumps(raw,ensure_ascii=False,indent=2)+'\n')
    archive = bundle(out / ZIP)
    heading = 'Squarefree remainders and related research'
    lead = 'Research papers, formal proofs and reproducible computations in number theory and its applications.'
    home = f'<h1>{heading}</h1><p class="lead">{lead}</p>'
    latest = entries['hooley']
    home += ('<aside class="feature"><p class="eyebrow">Featured preprint · 29 December 2026</p>'
             '<h2>' + link(slug(latest)+'/', title(latest)) + '</h2><p>' + esc(latest['summary'])
             + '</p><nav>' + link('hooley/','Read online') + ' ' + link('hooley/hooley.pdf','PDF')
             + ' ' + link('hooley/proof.html','Lean proof') + '</nav></aside>')
    for topic, keys in groups.items():
        home += '<h2>' + esc(topic) + '</h2><ul class="directory">'
        for key in keys.split():
            e = entries[key]
            publish(out, e, entries, topic, archive)
            home += '<li>' + link(slug(e)+'/', e['title'])
            if e.get('doi'):
                home += '<small>' + link(e['doi_url'], 'DOI') + '</small>'
            home += '</li>'
        home += '</ul>'
    home += ('<h2>Download the collection</h2><p>' + link(ZIP,'Public sources and proof files')
             + ' · ' + link('SHA256SUMS', 'Site checksums') + ' · ' + link('sitemap.xml', 'Sitemap')
             + '</p><p>The archive contains the site builder, locally hosted projects, and instructions '
             'in <code>research/REUSE.md</code>. For entries hosted on Zenodo, download the files from the linked deposit.</p>')
    write(out,'index.html',page(base,heading,lead,home,prefix='./',kind='website'))
    urls = [base] + [e['url'] for e in raw]
    write(out,'sitemap.xml','<?xml version="1.0" encoding="UTF-8"?>\n'
          '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
          + ''.join('  <url><loc>'+esc(u)+'</loc></url>\n' for u in urls) + '</urlset>\n')
    names = sorted(p.relative_to(out).as_posix() for p in out.rglob('*')
                   if p.is_file() and p != out/'SHA256SUMS')
    write(out, 'SHA256SUMS', hashes(out,names))
    print(f'{len(entries)} pages, {len(archive)} archived sources, {len(names)} deployment files checked')


def base_url(s):
    u = urlsplit(s)
    if (u.scheme not in ('http','https') or not u.hostname or u.username is not None
            or u.query or u.fragment or any(v in {'.','..'} for v in u.path.split('/'))
            or any(c.isspace() for c in s) or not re.fullmatch(r'[/a-zA-Z0-9_.~-]*',u.path)):
        raise argparse.ArgumentTypeError('Use an absolute HTTP(S) URL without credentials, queries or fragments')
    return s.rstrip('/')+'/'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=OUT)
    parser.add_argument('--base-url', type=base_url, default=SITE)
    args = parser.parse_args()
    folder = args.out.resolve()
    if folder != OUT and folder.exists() and any(folder.iterdir()):
        parser.error('Use an empty directory for a custom deployment')
    build(folder, args.base_url)
