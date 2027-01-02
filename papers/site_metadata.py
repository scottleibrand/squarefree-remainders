"""Citation formats for signed notes and registered preprints."""
from html import escape
import json
from datetime import date

FORMATS = (('bib', 'BibTeX'), ('ris', 'RIS'), ('csl.json', 'CSL JSON'))


def person(display):
    family, given = display.split(', ', 1)
    return {'given': given, 'family': family}


def full_name(display):
    author = person(display)
    return author['given'] + ' ' + author['family']


def reference_url(ref):
    return doi_link(ref['doi']) if ref.get('doi') else ref['url']


def doi_link(doi):
    return 'https://doi.org/' + doi


def tags(entry):
    c = entry.get('citation')
    title = (c or entry)['title']
    data = {
        '@context': 'https://schema.org',
        '@type': 'ScholarlyArticle' if c else 'CreativeWork',
        'headline': title, 'name': title, 'inLanguage': 'en',
        'url': entry['url'], 'description': entry['summary'],
        'keywords': entry['keywords']
    }
    if entry.get('date'):
        data['datePublished'] = entry['date']
    if entry.get('version'):
        data['version'] = entry['version']
    if entry.get('license') == 'Apache-2.0':
        data['license'] = 'https://www.apache.org/licenses/LICENSE-2.0'
    if entry.get('doi'):
        data['identifier'] = doi_link(entry['doi'])
        data['sameAs'] = doi_link(entry['doi'])
    if entry.get('hexagon'):
        data['sameAs'] = ([entry['doi_url']] if entry.get('doi') else []) + [entry['hexagon']['url']]
    if entry.get('pdf_url'):
        data['encoding'] = {'@type': 'MediaObject', 'encodingFormat': 'application/pdf',
                            'contentUrl': entry['pdf_url']}
    if entry.get('archive_url'):
        data['associatedMedia'] = {'@type': 'MediaObject', 'encodingFormat': 'application/zip',
                                   'contentUrl': entry['archive_url']}
    if entry.get('references'):
        data['citation'] = [{'@type': r.get('type', 'ScholarlyArticle'), 'name': r['title'],
                             'url': reference_url(r), 'identifier': reference_url(r),
                             'author': [{'@type': 'Person', 'name': a} for a in r['authors']]}
                            for r in entry['references']]
    if entry.get('research_credit'):
        data['creditText'] = entry['research_credit']
    fields = []
    if c:
        data['abstract'] = entry.get('abstract', entry['summary'])
        data['author'] = [{'@type': 'Person', 'name': full_name(a)} for a in c['authors']]
        fields = [('title', title), *[('author', a) for a in c['authors']],
                  ('publication_date', c['date'].replace('-', '/')),
                  ('abstract_html_url', entry['url']), ('language', 'en'),
                  ('keywords', ', '.join(entry['keywords']))]
        for key in ('doi', 'pdf_url'):
            if entry.get(key):
                fields.append((key, entry[key]))
        for ref in entry.get('references', []):
            text = ', '.join(ref['authors']) + '. ' + ref['title'] + '. '
            if ref.get('venue'):
                text += ref['venue'] + '. '
            fields.append(('reference', text + reference_url(ref)))
    highwire = ''.join(f'<meta name="citation_{k}" content="{escape(v)}">\n' for k, v in fields)
    payload = json.dumps(data, ensure_ascii=False, sort_keys=True).replace('<', r'\u003c')
    return highwire + '<script type="application/ld+json">' + payload + '</script>\n'


def citations(entry):
    c = entry['citation']
    date.fromisoformat(c['date'])
    year = c['date'][:4]
    ident = 'leibrand' + year + '-' + entry['id']
    url = entry.get('doi_url', entry['url'])
    fields = [('author', ' and '.join(c['authors'])), ('title', '{' + c['title'] + '}'),
              ('year', year), ('url', url)]
    ris = ['TY  - UNPB', 'TI  - ' + c['title'], *['AU  - ' + a for a in c['authors']],
           'PY  - ' + year, 'DA  - ' + c['date'].replace('-', '/'), 'UR  - ' + url]
    csl = {'id': ident, 'type': 'manuscript', 'title': c['title'],
           'author': [person(a) for a in c['authors']],
           'issued': {'date-parts': [[int(v) for v in c['date'].split('-')]]},
           'URL': url, 'abstract': entry.get('abstract', entry['summary'])}
    if entry.get('doi'):
        fields.append(('doi', entry['doi']))
        ris.append('DO  - ' + entry['doi'])
        csl['DOI'] = entry['doi']
    note = 'Preprint' if entry.get('doi') or entry.get('concept_doi') else 'Research note'
    if entry.get('version'):
        note += ', version ' + entry['version']
        csl['version'] = entry['version']
    fields.append(('note', note))
    ris += ['N1  - ' + note, 'AB  - ' + entry.get('abstract', entry['summary'])]
    if entry.get('pdf_url'):
        ris.append('L1  - ' + entry['pdf_url'])
    def bib(k, v):
        for ch in ('&', '%', '_', '$', '#'):
            v = v.replace(ch, '\\' + ch)
        return '  ' + k + ' = {' + v + '}'
    return {
        'bib': '@misc{' + ident + ',\n' + ',\n'.join(bib(*p) for p in fields) + '\n}\n',
        'ris': '\n'.join(ris + ['ER  -', '']),
        'csl.json': json.dumps([csl], ensure_ascii=False, indent=2) + '\n',
    }
