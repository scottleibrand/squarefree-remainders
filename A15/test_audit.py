import unittest
from audit import *
class Tests(unittest.TestCase):
    def test_census(self):
        low,high=read_census()
        self.assertEqual(len(high),32)
        self.assertTrue(all(cut(i)<cut(i+1) for i in range(32)))
        self.assertEqual(sum((cut(i+1)-cut(i))//2 for i in range(32)),(T-N)//2-1)
        self.assertEqual(low['A'][0],8468670)
    def test_success(self):
        self.assertEqual(classify(N)[0],15)
        self.assertEqual(classify(T)[0],0)
    def test_low_corruption(self):
        low,_=read_census()
        rows=path('B',0).read_text().splitlines()
        read_low(rows,'B',0,low['B'],{})
        self.assertRaises(ValueError,read_low,rows,'B',1,low['B'],{})
        i=next(i for i,s in enumerate(rows) if s.startswith('found '))
        for replacement in [[],[rows[i],rows[i]],['found 1 '+'0 '*14]]:
            self.assertRaises(ValueError,read_low,rows[:i]+replacement+rows[i+1:],'B',0,low['B'],{})
    def test_high_corruption(self):
        _,high=read_census()
        lines=path('H',0).read_text().splitlines()
        read_high(lines,0,high[0],{})
        for r in (lines[:-1],lines[:3]+lines[4:],lines[:2]+lines[1:],lines[:1]+[f'found {T}']+lines[1:]):
            self.assertRaises(ValueError,read_high,r,0,high[0],{})
if __name__=='__main__':unittest.main()
