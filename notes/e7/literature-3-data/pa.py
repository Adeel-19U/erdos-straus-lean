import re,sys
t=open(sys.argv[1]).read()
for e in re.findall(r'<entry>(.*?)</entry>',t,re.S):
  def g(k):
    m=re.search(r'<%s[^>]*>(.*?)</%s>'%(k,k),e,re.S); return ' '.join(m.group(1).split()) if m else '?'
  au=', '.join(re.findall(r'<name>(.*?)</name>',e))
  print('##',g('id').split('/')[-1],g('published')[:10],'|',au,'|',g('title'),'|',g('arxiv:journal_ref')); print(g('summary')); print()
