"""Produce a standalone offline copy of the graph, without any external assets."""
from pathlib import Path
here=Path(__file__).resolve().parent
p=here/'explorer'
s=(p/'index.html').read_text().replace('<link rel="stylesheet" href="app.css">',
    '<style>\n'+(p/'app.css').read_text()+'</style>')
for script in ('data.js','app.js'):
    body=(p/script).read_text()
    assert '</script>' not in body
    s=s.replace(f'<script src="{script}"></script>','<script>\n'+body+'</script>')
assert 'src=' not in s and 'fetch(' not in s and '<link ' not in s
(here/'spare-tries.html').write_text(s)
