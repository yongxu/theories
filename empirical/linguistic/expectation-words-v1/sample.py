import time,urllib.error,json,re,random,urllib.request,urllib.parse
from concurrent.futures import ThreadPoolExecutor
API='https://zh.wikisource.org/w/api.php?'
def get(**k):
    k.update(format='json',formatversion='2')
    r=urllib.request.Request(API+urllib.parse.urlencode(k),headers={'User-Agent':'classical-text-sampling-script/0.1 (one-off research read)'})
    for a in range(5):
        try:
            x=json.load(urllib.request.urlopen(r,timeout=40)); time.sleep(1.5); return x
        except urllib.error.HTTPError as e:
            if e.code!=429: raise
            time.sleep(min(20,float(e.headers.get('Retry-After') or 8)))
    raise SystemExit('still limited')
def titles(p):
    return [x['title'] for x in get(action='query',list='allpages',aplimit='200',apfilterredir='nonredirects',apprefix=p)['query']['allpages'] if '全覽' not in x['title']]
books=['孟子/','莊子/','韓非子/','呂氏春秋/','國語/','荀子/','史記/','史记/']
T=[]
for b in books:
    t=titles(b); print(b,len(t)); T+=t
chunks=[T[i:i+40] for i in range(0,len(T),40)]
def pull(c):
    return [(p['title'],p['revisions'][0]['slots']['main']['content']) for p in get(action='query',prop='revisions',rvprop='content',rvslots='main',titles='|'.join(c))['query']['pages'] if 'revisions' in p]
pages=[x for c in chunks for x in pull(c)]
def clean(t):
    t=re.sub(r'<ref.*?</ref>|<!--.*?-->|<[^>]+>','',t,flags=re.S)
    for _ in range(4): t=re.sub(r'\{\{[^{}]*\}\}|\{\|.*?\|\}','',t,flags=re.S)
    t=re.sub(r'\[\[(?:[^\]|]*\|)?([^\]]*)\]\]',r'\1',t); t=re.sub(r"[=*#:']{2,}|^[*#:]+",'',t,flags=re.M)
    return re.sub(r'[ \t　]+','',t)
sents=[]
for ti,t in sorted(pages):
    for para in clean(t).split('\n'):
        ss=re.findall(r'[^。！？；]+[。！？；][」』]*',para)
        for i,s in enumerate(ss): sents.append((ti,ss[i-1] if i else '',s,ss[i+1] if i+1<len(ss) else ''))
print('pages',len(pages),'sentences',len(sents),'chars',sum(len(s[2]) for s in sents))
pat={'必':'必','果':'果','竟':'竟','豈':'豈','雖':'雖','故':r'(?:^|，|「|：)故','猶':'猶','固':'固','宜':'宜','孰':'孰','微':r'(?:^|，|「|：|曰)微[^，。]{1,6}，','乃':'乃','而':'，而'}
rng=random.Random(20261224); out=[]
import collections
cnt={}
for c,p in pat.items():
    hits=[(k,m) for k,s in enumerate(sents) for m in re.finditer(p,s[2]) if 6<=len(s[2])<=90]
    cnt[c]=len(hits); n=12 if c in '果竟固宜猶孰微' else 8
    for k,m in rng.sample(hits,min(n,len(hits))):
        s=sents[k]; pos=m.start()+m.group().index(c)
        out.append(dict(c=c,src=s[0],text=(s[1][-50:]+s[2][:pos]+'【'+c+'】'+s[2][pos+1:]+s[3][:40])))
print(cnt)
rng.shuffle(out)
for i,o in enumerate(out,1): o['id']=i
json.dump(out,open('items.json','w'),ensure_ascii=False,indent=0)
json.dump(sents,open('sents.json','w'),ensure_ascii=False)
print(len(out))
