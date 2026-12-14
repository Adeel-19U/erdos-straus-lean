import json,re,html,glob,sys
for f in sorted(glob.glob('zrec/*.json')):
    try: d=json.load(open(f))
    except Exception: print(f,'ERR'); continue
    if 'metadata' not in d: print(f,str(d)[:100]); continue
    m=d['metadata']
    desc=' '.join(re.sub(r'<[^>]+>',' ',html.unescape(m.get('description',''))).split())
    fl=d.get('files')
    files=[x['key'] for x in fl] if isinstance(fl,list) else list((fl or {}).get('entries',{}).keys())
    print('##',f.split('/')[1][:-5],'latest',d['id'],m.get('publication_date'),'v',m.get('version'),'|',m['title'][:160],'|',', '.join(c['name'] for c in m['creators']))
    print('   files:',files[:10])
    print('  ',desc[:int(sys.argv[1])]); print()
