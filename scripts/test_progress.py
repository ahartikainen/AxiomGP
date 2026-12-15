"""Standard-library checks for the progress inventory and generated views."""
from collections import Counter
from html.parser import HTMLParser
import unittest
import xml.etree.ElementTree as ET

import progress


class InventoryHTML(HTMLParser):
    def __init__(self):
        super().__init__()
        self.items = []
        self.theorems = 0
        self.in_theorems = False

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == 'button' and 'data-key' in attrs:
            self.items.append(attrs['data-key'])
        if tag == 'tbody' and attrs.get('id') == 'theorem-rows':
            self.in_theorems = True
        if tag == 'tr' and self.in_theorems:
            self.theorems += 1

    def handle_endtag(self, tag):
        if tag == 'tbody':
            self.in_theorems = False


class ProgressTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = progress.ROOT
        cls.data = progress.collect(cls.root)
        cls.template = (cls.root / 'scripts/progress_template.html').read_text(encoding='utf-8')

    def test_inventory_complete(self):
        ids = []
        for f in progress.load(self.root, 'research/roadmap.json')['families']:
            ids.extend('roadmap:' + i['id'] for i in f['items'])
        for filename, key, prefix in [('verification/current.json','algorithms','scopes:'),('benchmarks/registry.json','adapters','benchmarks:'),('verification/delivery.json','targets','delivery:')]:
            ids.extend(prefix+i['id'] for i in progress.load(self.root, filename)[key])
        self.assertEqual(Counter(ids), Counter(r['key'] for r in self.data['rows']))
        self.assertEqual(len(ids),len(set(ids)))
        keys=set(ids)
        for row in self.data['rows']:
            self.assertTrue(set(row.get('links', [])) <= keys)
        self.assertEqual(len(self.data['theorems']), len(progress.load(self.root,'verification/theorems.json')['theorems']))

    def test_svg_and_html_include_every_item(self):
        svg=ET.fromstring(progress.svg(self.data))
        svg_keys=[g.attrib['data-item'] for g in svg.findall('.//{http://www.w3.org/2000/svg}g') if 'data-item' in g.attrib and not g.attrib['data-item'].startswith('legend:')]
        expected=Counter(r['key'] for r in self.data['rows'])
        self.assertEqual(Counter(svg_keys), expected)
        parser=InventoryHTML()
        parser.feed(progress.page(self.data,self.template))
        self.assertEqual(Counter(parser.items), expected)
        self.assertEqual(parser.theorems, len(self.data['theorems']))

    def test_statuses_do_not_promote_partial(self):
        self.assertEqual(progress.roadmap_style('partial_L2'), ('L2','partial'))
        self.assertEqual(progress.roadmap_style('planned'), ('planned','planned'))
        for level in progress.LEVELS:
            self.assertEqual(progress.roadmap_style('reference_'+level), (level,'full'))
            self.assertEqual(progress.roadmap_style('partial_'+level), (level,'partial'))
        with self.assertRaises(ValueError):
            progress.roadmap_style('reference_L5')
        self.assertEqual(progress.COLORS['L4'], '#15803d')
        self.assertNotEqual(progress.COLORS['L4'], progress.COLORS['L3'])
        for row in self.data['rows']:
            if row['view']=='roadmap':
                self.assertEqual((row['level'], row['kind']), progress.roadmap_style(row['status']))

    def test_readme_preserves_unmanaged_content(self):
        block=progress.readme_block(self.data)
        old='prefix\n'+progress.BEGIN+'\nstale\n'+progress.END+'\nsuffix'
        self.assertEqual(progress.replace_readme(old,block),'prefix\n'+block+'\nsuffix')
        with self.assertRaises(ValueError):
            progress.replace_readme('no markers', block)

    def test_deterministic_generation(self):
        self.assertEqual(progress.svg(self.data), progress.svg(progress.collect(self.root)))
        self.assertEqual(progress.page(self.data,self.template),progress.page(progress.collect(self.root),self.template))


if __name__ == '__main__':
    unittest.main()
