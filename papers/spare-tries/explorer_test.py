"""Headless regression checks for the local standalone chart."""
from pathlib import Path
import os,sys
from playwright.sync_api import sync_playwright

def main():
    markup=(Path(__file__).resolve().parent/'spare-tries.html').read_text()
    target=Path(os.getenv('GRAPH_SHOTS','/tmp'))
    with sync_playwright() as driver:
        browser=driver.chromium.launch(executable_path='/usr/bin/chromium',headless=True,args=['--disable-dev-shm-usage'])
        for width in [1000,390,320]:
            page=browser.new_page(viewport={'width':width,'height':1100},device_scale_factor=1)
            errors=[]
            page.on('pageerror',lambda e:errors.append(str(e)))
            page.set_content(markup)
            loc=page.locator
            def rendered():
                page.evaluate('()=>new Promise(resolve=>requestAnimationFrame(()=>requestAnimationFrame(()=>resolve(true))))')
                assert page.evaluate('document.documentElement.scrollWidth <= window.innerWidth'),width
                assert not errors, errors
            def pick(id,val):
                page.eval_on_selector('#'+id, '''(s,n)=>{s.value=n;s.dispatchEvent(new Event("input"))}''',str(val))
                rendered()
            rendered()
            page.screenshot(path=target/f'g{width}.png')
            assert 'at least 18 must exceed 229' in loc('#reading').inner_text(),loc('#reading').inner_text()
            assert '64 square divisors' in loc('#wstatus').text_content()
            canvas=loc('#plot')
            before=canvas.screenshot()
            box=canvas.bounding_box()
            x,y=box['x']+box['width']/2,box['y']+box['height']/2
            page.mouse.move(x,y)
            page.mouse.down()
            page.mouse.move(x-115,y+58,steps=5)
            page.mouse.up()
            rendered()
            assert before!=canvas.screenshot()
            loc('#home').click()
            pick('count',56)
            assert loc('#count').input_value()=='59'
            assert '56–58, 63' in loc('#holes').inner_text()
            pick('count',64)
            assert 'at least 35' in loc('#reading').inner_text(),loc('#reading').inner_text()
            loc('#cut').check()
            rendered()
            page.screenshot(path=target/f'cut{width}.png')
            loc('#cut').uncheck()
            loc('#y').select_option('used')
            rendered()
            assert loc('#limit').input_value()=='all'
            assert '64 of 64' in loc('#numbers').inner_text()
            pick('k',15)
            assert '15 of 60 tries used (25%)' in loc('#numbers').inner_text()
            pick('k',64)
            pick('r',0)
            page.screenshot(path=target/f'percent{width}.png')
            loc('#y').select_option('reserve')
            loc('#limit').select_option('80')
            loc('#swap').click()
            rendered()
            assert loc('#y').input_value()=='all'
            loc('#flat').click()
            rendered()
            assert loc('#y').input_value()=='reserve'
            page.screenshot(path=target/f'flat{width}.png')
            loc('#y').select_option('total')
            rendered()
            assert 'a try has to fit' in loc('#percentNote').inner_text()
            for j,lo in [(2,2),(16,48),(64,0),(65,0)]:
                loc('#at'+str(j)).click()
                rendered()
                assert (loc('#k').input_value(),loc('#r').input_value())==(str(j),str(lo))
                if j==16:
                    assert '72' in loc('#interval').inner_text() and '48 to 56' in loc('#interval').inner_text()
                    page.screenshot(path=target/f'sixteen{width}.png')
            loc('#at64').click()
            loc('#y').select_option('used')
            rendered()
            assert 'Upper limit' in loc('#lowLegend').inner_text()
            page.screenshot(path=target/f'pcflat{width}.png')
            loc('#y').select_option('reserve')
            loc('#limit').select_option('80')
            for idx in [1,15,16,21,64,83,110]:
                pick('k',idx)
                assert f'All {idx} square divisors' in loc('#wstatus').text_content()
            loc('#end').select_option('257')
            loc('#limit').select_option('all')
            pick('k',257)
            assert '185 distinct' in loc('#reading').inner_text()
            assert '257 square divisors' in loc('#wstatus').text_content()
            loc('#z').select_option('all')
            loc('#volume').click()
            loc('#y').select_option('used')
            rendered()
            loc('#end').select_option('83')
            loc('#limit').select_option('20')
            pick('k',64);pick('r',0)
            page.eval_on_selector('#finite','e=>e.click()')
            rendered()
            assert '0 above 229' in loc('#reading').inner_text()
            loc('#solid').click()
            loc('#y').select_option('big')
            rendered()
            assert loc('#z').input_value()=='reserve'
            assert loc('#count').input_value()=='0'
            loc('#z').select_option('used')
            assert loc('#limit').input_value()=='all'
            pick('k',2)
            assert '2 of 4 tries used (50%)' in loc('#numbers').inner_text()
            loc('#limits').click()
            rendered()
            assert '66 powers' in loc('#edgeResult').inner_text(),loc('#edgeResult').inner_text()
            page.screenshot(path=target/f'limits{width}.png')
            loc('#case8').click()
            rendered()
            assert '64 powers' in loc('#edgeResult').inner_text()
            loc('#case9').click()
            loc('#straight').click()
            rendered()
            page.screenshot(path=target/f'side{width}.png')
            loc('#case17').click()
            rendered()
            assert '66 powers' in loc('#edgeResult').inner_text(),loc('#edgeResult').inner_text()
            loc('#straight').click()
            loc('#edgeY').select_option('reserve')
            rendered()
            page.screenshot(path=target/f'cap{width}.png')
            for cap,ans in [(18,64),(17,66),(15,69),(12,72)]:
                pick('edgeQ',cap)
                assert str(ans)+' powers' in loc('#edgeResult').inner_text(),loc('#edgeResult').inner_text()
            loc('#caseAll').click()
            for active,ans in [(0,64),(8,64),(9,66),(10,66),(11,69),(13,72),(16,75)]:
                pick('edgeM',active)
                assert str(ans)+' powers' in loc('#edgeResult').inner_text(),loc('#edgeResult').inner_text()
            loc('#solid').click()
            rendered()
            page.close()
            print('OK',width,flush=True)
        browser.close()

if __name__=='__main__':main()
