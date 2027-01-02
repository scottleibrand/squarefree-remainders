"""Render the Hooley manuscript into static MathML, using TeX's own equation numbers.

Only needed to regenerate the checked-in fragment. Uses Python 3.10+, lxml,
Pandoc 3.1 and pdfLaTeX. No JavaScript or remote resources at reading time.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

from lxml import etree, html

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / 'hooley' / 'paper'
OUT = ROOT / 'rendered' / 'hooley.html'


def tex_labels():
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(['pdflatex', '-no-shell-escape', '-halt-on-error',
                        '-interaction=batchmode', '-output-directory=' + tmp,
                        'hooley.tex'], cwd=PAPER, check=True, stdout=subprocess.PIPE)
        aux = (Path(tmp) / 'hooley.aux').read_text()
    labels = dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([0-9.]+)\}', aux))
    refs = dict(re.findall(r'\\bibcite\{([^}]+)\}\{([0-9]+)\}', aux))
    if len(refs) != 9 or sum(key.startswith('eq:') for key in labels) != 19:
        raise ValueError('Unexpected bibliography or equation numbering')
    return labels, refs


def convert():
    src = (PAPER / 'hooley.tex').read_text()
    src = re.sub(r'\\input\{(\w+)\}', lambda m: (PAPER / (m[1]+'.tex')).read_text(), src)
    preamble, body = src.split(r'\begin{document}', 1)
    # The page template supplies the exact title, credits, and version.
    body = body[body.index(r'\begin{abstract}'):]
    body = body.replace(r'\begin{abstract}',r'\section*{Abstract}').replace(r'\end{abstract}','')
    body = re.sub(r'\\cod\{([^}]+)\}', lambda m: r'\texttt{' + m[1].replace('_',r'\_') + '}', body)

    display = re.compile(r'\\\[(.*?)\\\]|\\begin\{(equation|align\*?)\}(.*?)\\end\{\2\}', re.S)
    equations = []
    for block in display.finditer(body):
        tag = re.findall(r'\\label\{(eq:[^}]*)\}', block[0])
        if len(tag) != (block[2] in ('equation','align')):
            raise ValueError('Unexpected number of labels on a display')
        equations.append(tag[0] if tag else None)
    cites = re.findall(r'\\cite(?:\[([^\]]*)\])?\{([^}]*)\}', body)
    # Pandoc does not handle \notag in aligned displays. Label the wrapper.
    body = re.sub(r'\\label\{eq:[^}]+\}|\\notag', '', body)
    text = preamble + r'\begin{document}' + body
    process = subprocess.run(['pandoc','-f','latex','-t','html5','--mathml','--wrap=none'],
                             input=text, capture_output=True, text=True, check=True)
    if process.stderr.strip():
        raise RuntimeError(process.stderr)
    document = html.fragment_fromstring(process.stdout, create_parent='article')
    return document, equations, cites


def make_fragment():
    labels, refs = tex_labels()
    doc, equations, cites = convert()
    heads = doc.xpath('./h1')
    if len(heads) != 9 or heads[0].text_content() != 'Abstract':
        raise ValueError('Missing abstract or section')
    for number, head in enumerate(heads):
        head.tag = 'h2'
        if number:
            if head.get('id') in labels and labels[head.get('id')] != str(number):
                raise ValueError('Section numbering drift')
            head.text = str(number) + '. ' + head.text
    for e in doc.xpath('./h4'):
        e.tag = 'h3'

    for node in doc.xpath('//div[@class="proposition" or @class="theorem" or @class="lemma"]'):
        number = node.xpath('.//strong')[0].text_content().split()[-1]
        if number != labels[node.get('id')]:
            raise ValueError('Theorem numbering drift')
    # Keep a long inline identity scrollable on a narrow screen.
    for node in doc.xpath('//math[@display="inline"]'):
        if len(node.findtext('.//annotation', default='')) >= 17:
            outer = etree.Element('span', {'class': 'inline'})
            outer.tail, node.tail = node.tail, None
            node.getparent().replace(node, outer)
            outer.append(node)
    maths = doc.xpath('//math[@display="block"]')
    for node, tag in zip(maths, equations, strict=True):
        outer = etree.Element('span', {'class':'formula'})
        outer.tail, node.tail = node.tail, None
        node.getparent().replace(node, outer)
        scroll = etree.SubElement(outer, 'span', {'class': 'expression'})
        scroll.append(node)
        if tag:
            outer.set('id',tag)
            a = etree.SubElement(outer, 'a', {'href':'#'+tag,'class':'number'})
            a.text = '(' + labels[tag] + ')'

    for a in doc.xpath('//a[@data-reference]'):
        tag = a.attrib.pop('data-reference')
        typ = a.attrib.pop('data-reference-type')
        a.text = '(' + labels[tag] + ')' if typ == 'eqref' else labels[tag]

    for span, (note, keys) in zip(doc.xpath('//span[@data-cites]'), cites, strict=True):
        if span.get('data-cites').split() != keys.split(','):
            raise ValueError('In-text citation mismatch')
        span.text = '['
        for i,key in enumerate(keys.split(',')):
            a = etree.SubElement(span, 'a', href='#ref-'+key)
            a.text = refs[key]
            a.tail = ', '
        a.tail = (', '+note.replace(r'\S','§').replace('--','–').replace('~','\u00a0') if note else '')+']'
    bib = doc.find('.//div[@class="thebibliography"]')
    bib.tag = 'ol'
    bib.set('id','references')
    label = etree.Element('h2')
    label.text='References'
    bib.addprevious(label)
    for p, key in zip(bib.findall('p'), refs, strict=True):
        p.tag = 'li'
        p.set('id','ref-'+key)
        if p.find('span') is not None:
            p.find('span').drop_tree()
    # The Lean declarations in section 8 link to the local source viewer.
    decls = doc.xpath('//table//tbody/tr/td[2]/code')
    if len(decls) != 18:
        raise ValueError('Incomplete proof table')
    for code in decls:
        a = etree.Element('a', href='proof.html#'+code.text)
        code.getparent().replace(code,a)
        a.append(code)
    if doc.xpath('//span[starts-with(@class,"math")]') or len(doc.xpath('//math')) < 420:
        raise ValueError('Missing MathML representation')
    links = {node.get('href')[1:] for node in doc.xpath('//a[starts-with(@href,"#")]')}
    missing = links-set(doc.xpath('//@id'))
    if missing:
        raise ValueError('Missing anchors: '+str(missing))
    doc.set('class','paper')
    doc.set('id','paper')
    return html.tostring(doc,encoding='unicode',method='html')+'\n'


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args=parser.parse_args()
    result=make_fragment()
    if args.check:
        if OUT.read_text()!=result:
            raise SystemExit('Regenerate papers/rendered/hooley.html')
    else:
        OUT.parent.mkdir(exist_ok=True)
        OUT.write_text(result)
    print(sha256(result.encode()).hexdigest(), OUT.name)
