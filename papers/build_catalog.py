"""Build the static research directory from papers/index.json (Python 3.9+)."""
from pathlib import Path
from html import escape as esc
import json

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'docs'
SITE = 'https://scottleibrand.github.io/squarefree-remainders/'
GH = 'https://github.com/scottleibrand/squarefree-remainders'
SNAP = '94caf5269f15fbc85d3edae981dc1185a9cc13fd'
groups = {
    'Erdős problem 11 and powers of two': 'search upper-bounds window-costs horizon law spacing towell windows transfer omissions classes cost orders issue11 model',
    'Concentration of divisors': 'hooley',
    'Squarefree correlations and sieve methods': 'uniform progressions tuples property-q coverings retention squarefree-digits',
    'Distinct and shifted-prime coverings': 'sharp grid273 smooth chen odd-gaps',
    'Discrete geometry and scheduling': 'rulers radar aachen',
    'Incomplete observations and diagnostic information': 'reliability groceries feedback binary menu',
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
entries = {e['id']: e for e in json.loads((ROOT/'papers/index.json').read_text())}
assert sorted(' '.join(groups.values()).split()) == sorted(entries)
def path(name):
    p = (ROOT/'papers'/name.split('#')[0]).resolve()
    assert p.is_file(), p
    return p.relative_to(ROOT).as_posix()

def link(url, label):
    return f'<a href="{esc(url)}">{esc(label)}</a>'

def citation_tags(entry):
    if not entry.get('citation'):
        return ''
    c = entry['citation']
    fields = [('title', c['title']), ('publication_date', c['date'].replace('-', '/')),
              ('abstract_html_url', entry['url'])]
    if entry.get('doi'):
        fields.insert(2, ('doi', entry['doi']))
    if entry.get('pdf_url'):
        fields.append(('pdf_url', entry['pdf_url']))
    fields.extend(('author', name) for name in c['authors'])
    for ref in entry.get('references', []):
        fields.append(('reference', ', '.join(ref['authors']) + '. ' + ref['title']
                       + '. https://doi.org/' + ref['doi']))
    return ''.join(f'<meta name="citation_{k}" content="{esc(v)}">\n' for k, v in fields)

def page(slug, title, subtitle, body, tags=''):
    folder = OUT/slug
    folder.mkdir(exist_ok=True)
    prefix = '../' if slug else './'
    url = SITE + (slug+'/' if slug else '')
    (folder/'index.html').write_text(f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)} · Research notes</title>
<meta name="description" content="{esc(subtitle)}">
{tags}<link rel="canonical" href="{url}">
<link rel="stylesheet" href="{prefix}style.css"></head>
<body><header>{link(prefix,'Research notes')} <nav>{link(GH,'GitHub')} &nbsp; {link(prefix+'index.json','JSON')}</nav></header>
<main><h1>{esc(title)}</h1><p class="lead">{esc(subtitle)}</p>
{body}</main>
<footer>Scott Leibrand · Research with OpenAI Codex · {link(GH+'/blob/main/REUSE.md','Reusing the proofs')}</footer></body></html>
''')

def item(key):
    e = entries[key]
    return '<li>'+link(e['url'], e['title'])+'</li>'

home = ''
for topic, keys in groups.items():
    home += '<h2>'+topic+'</h2><ul>'
    for key in keys.split():
        e = entries[key]
        slug = e['url'][len(SITE):].rstrip('/')
        assert slug and '/' not in slug and e['url']==SITE+slug+'/'
        row = item(key)
        if e.get('doi_url'):
            row = row.removesuffix('</li>') + ' · ' + link(e['doi_url'], 'DOI') + '</li>'
        home += row
        guide = path(e['instructions'])
        directory = guide.rpartition('/')[0]
        files = list(dict.fromkeys([path(s) for s in e['sources']] +
                 [path(str(Path(e['instructions']).parent/x)) for x in extras.get(key,[])]))
        links = [link(GH+'/blob/main/'+guide,'Verification guide'),
                 link(GH+'/tree/main/'+directory if directory else GH,'Source directory')]
        if key == 'hooley':
            links.extend([link('hooley.pdf', 'Read locally (PDF)'), link('hooley-sources.zip', 'Full source archive'), link('SHA256SUMS', 'Checksums')])
        if key == 'chen':
            links.append(link('https://arxiv.org/pdf/2610.35139v1#page=18', 'Chen’s Problem 6.3'))
            links.append(link('https://doi.org/10.48550/arXiv.2610.35139', 'Chen’s paper'))
        if key == 'horizon':
            (OUT/slug).mkdir(exist_ok=True)
            (OUT/slug/'explore.html').write_bytes((ROOT/directory/'spare-tries.html').read_bytes())
            links.insert(0, link(e['url']+'explore.html', 'Explore the interactive graph'))
        if e.get('pdf'):
            links.append(link(GH+'/blob/main/'+path(e['pdf']),'Paper (PDF)'))
        for field, name in [('doi_url','Zenodo'),('release','Release')]:
            if e.get(field):
                links.append(link(e[field], 'Zenodo DOI ' + e['doi'] if field == 'doi_url' else name))
        body = '<p>' + esc(e['research_credit']) + '</p>' if e.get('research_credit') else ''
        body += '<p class="links">'+' · '.join(links)+'</p><h2>Scope</h2><p>'+esc(e['scope'])+'</p>'
        if key in {'chen', 'hooley'}:
            body += '<h2>References</h2><ul>' + ''.join(
                '<li>' + esc(', '.join(ref['authors'])) + '. ' +
                link('https://doi.org/' + ref['doi'], ref['title']) + '</li>'
                for ref in e['references']) + '</ul>'
        for ref in (e.get('references', []) if key == 'radar' else []):
            body += '<h2>Original problem</h2><p>We study the codebook bounds in Section 4 under the coverage condition in equation (5) of '
            body += link('https://doi.org/'+ref['doi'],ref['title'])+' by '
            body += esc(' and '.join(ref['authors']))+' ('+link('https://doi.org/'+ref['preprint'],'arXiv')+').</p>'
        body += '<h2>Verification</h2>'
        if key in quick:
            body += '<p>'+esc(quick[key])+'</p>'
        body += '<ul>'+''.join('<li>'+link(GH+'/blob/main/'+s,s.split('/')[-1])+'</li>' for s in files)+'</ul>'
        if key in quick:
            body += '<p>'+link(GH+'/tree/'+SNAP+'/'+directory,'Source snapshot for the note')+'</p>'
        if e['declarations']:
            body += '<h2>Lean declarations</h2><p>'+' · '.join('<code>'+esc(d)+'</code>' for d in e['declarations'])+'</p>'
        if e['related']:
            body += '<h2>Related results</h2><ul>'+''.join(item(i) for i in e['related'])+'</ul>'
        page(slug,e.get('citation', e)['title'],e['summary'],body,citation_tags(e))
    home += '</ul>'
page('', 'Squarefree remainders and related research',
     'Browse the results by topic. Each note links to its assumptions, source files and verification instructions.', home)
(OUT/'index.json').write_bytes((ROOT/'papers/index.json').read_bytes())
