"""Prescribed finite test. Python standard library, arbitrary precision, one thread."""
from itertools import combinations
from hashlib import sha256
import json

def trim(p):
    while len(p)>1 and p[-1]==0:
        p.pop()
    return p

def coeff(p, j):
    return p[j] if 0 <= j < len(p) else 0

def step(a,b,t,q=1):
    # Piecewise implementation of the original formula, without the proof variable W.
    raw=[coeff(a,k)+q*coeff(a,k-1)+coeff(b,k) for k in range(max(len(a)+1,len(b)))]
    return trim([coeff(raw,k)+t*coeff(raw,k-1) for k in range(len(raw)+1)]), [0]+a

def enumerate_labels(i,s,ell=3):
    # Each bit is a distinct vertex. No recurrence, no use of previous prefixes.
    labels=[f'v:{k}' for k in range(i+1)]
    edges=[]
    for k in range(1,i+1):
        private=[f'p:{k}:{j}' for j in range(ell-2)]
        labels.extend(private)
        edges.append([f'v:{k-1}',f'v:{k}']+private)
    for k in sorted(s):
        private=[f't:{k}:{j}' for j in range(ell-1)]
        labels.extend(private)
        edges.append([f'v:{k}']+private)
    assert len(labels)==len(set(labels)) and all(len(set(e))==ell for e in edges)
    masks=[sum(1<<labels.index(v) for v in edge) for edge in edges]
    counts=[[0]*(len(labels)+1) for _ in range(2)]
    digest=sha256()
    for bits in range(1<<len(labels)):
        if all((bits & mask).bit_count()<=1 for mask in masks):
            counts[(bits>>i)&1][bits.bit_count()]+=1
            digest.update(bits.to_bytes((len(labels)+7)//8,'little'))
    return tuple(trim(c) for c in counts), dict(labels=labels,edgeMasks=masks,
                                              validMasksSHA256=digest.hexdigest())

def row(a,b,j):
    l,m,r=[coeff(a,k) for k in [j-1,j,j+1]]
    u,v,w=[coeff(b,k) for k in [j-1,j,j+1]]
    da=m*m-l*r
    db=v*v-u*w
    cross=2*m*v-l*w-u*r
    total=(m+v)**2-(l+u)*(r+w)
    assert total==da+db+cross
    return [j,[l,m,r],[u,v,w],da,db,cross,total]

def plus(x,y):
    return trim([coeff(x,j)+coeff(y,j) for j in range(max(len(x),len(y)))])

def ordered(x,y):
    return all(coeff(x,i)*coeff(y,j)>=coeff(y,i)*coeff(x,j)
               for i,j in combinations(range(-1,max(len(x),len(y))+1),2))

def minor_checks(a,b):
    # q=1 in the six approved examples.
    v=b[1:]
    w=plus(a,v)
    f=plus(a,[0]+w)
    assert all(x>0 for x in a+v+w+f)
    assert len(a)==len(w) and len(f)==len(a)+1
    assert ordered(w,a) and ordered(a,[0]+w)
    assert ordered(a,f) and ordered(f,[0]+w) and ordered(w,f)
    assert ordered([0]+w,[0]+a)
    for k in range(-1,len(f)+2):
        F=lambda i:coeff(f,i)
        U=lambda i:coeff(a,i)
        W=lambda i:coeff(w,i)
        R=F(k)*F(k-1)-F(k-2)*F(k+1)
        E=U(k-1)*F(k)-U(k)*F(k-1)
        parts=(F(k-1)*U(k)-F(k-2)*U(k+1), W(k-2)*F(k)-W(k)*F(k-2))
        assert sum(parts)==R-E and min(parts)>=0 and E>=0
    return w,f

def main():
    assert __debug__
    cases=[(1,{0,1}),(1,{1}),(4,{1,3}),(4,{0,1,4}),(4,set()),(4,set(range(5)))]
    ctrl=[];diff=[];reports=[];negative=[];total_inputs=0;interior=0
    for cid,(n,S) in enumerate(cases):
        a=([1,2] if 0 in S else [1]); b=[0,1]
        for i in range(n+1):
            s={k for k in S if k<=i}
            if i:
                last=a
                t=2 if i in S else 0
                if cid==0 and i==1:
                    assert t==2
                    wrong=step(a,b,0)
                a,b=step(a,b,t)
                assert b==[0]+last
            elif cid==0:
                wrong=(a,b)
            ab,labels=enumerate_labels(i,s)
            total_inputs+=1<<len(labels['labels'])
            assert ab==(a,b),(cid,i,ab,(a,b))
            assert len(a)-1==i+len(s)
            assert len(b)-1==(1 if i==0 else i+len(s-{i}))
            assert b[0]==0 and a[0]==1
            c=plus(a,b); top=len(c)-1
            rows=[]
            for j in range(-1,top+2):
                z=row(a,b,j)
                assert z==row(*ab,j)
                if 1<=j<top:
                    interior+=1
                if min(z[3:6])<0:
                    negative.append([cid,i,z])
                if z[-1]<0:
                    raise AssertionError(('real negative',cid,i,z))
                rows.append(z)
            w,f=minor_checks(a,b)
            reports.append(dict(id=cid,n=n,S=sorted(S),i=i,s=sorted(s),**labels,
                    original=ab,recurrence=(a,b),support=[[0,len(a)-1],[1,len(b)-1]],
                    C=c,W=w,F=f,rows=rows))
            if cid==0:
                ctrl.append({'prefix':i,'correct':ab,'wrong':wrong})
                for label,p,h in zip('AB',ab,wrong):
                    for k in range(max(len(p),len(h))):
                        if coeff(p,k)!=coeff(h,k):
                            diff.append([i,label,k,coeff(p,k),coeff(h,k)])
    assert len(reports)==24 and diff and diff[0]==[1,'A',1,6,4]
    assert all(item[1]=='A' for item in diff)
    print(json.dumps(dict(header=['j','A triple','B triple','Da','Db','M','T'],
        cases=reports,control=ctrl,differences=diff,negative=negative,
        summary=dict(prefixes=len(reports),masks=total_inputs,rows=sum(len(r['rows']) for r in reports),
                     interior=interior,first_difference=diff[0],negative_parts=len(negative))),
        ensure_ascii=False,sort_keys=True,indent=1))
if __name__=='__main__':
    main()
