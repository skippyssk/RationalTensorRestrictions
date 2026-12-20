"""Finite checks for the three-site example. Uses only the Python standard library."""
from itertools import product
from collections import defaultdict
from math import prod

c=(0,1,2)
U=[((x,x,x),2) for x in range(8)]+[((x,x^1,x^2),-1) for x in range(8)]

def alpha(x,q):
    if q%2:
        a,b,d=x&1,(x>>1)&1,(x>>2)&1
        y=d+2*(a^d)+4*b
        i=3
    else:
        y=i=0
    while i<q:
        a,b=(x>>i)&1,(x>>(i+1))&1
        y+=(b+2*(a^b))<<i
        i+=2
    return y

def linear(h,k,q):
    image=[0]
    for b in [h,k]+[1<<i for i in range(q)]:
        if b not in image: image.extend([x^b for x in image])
    assert len(image)==2**q and image[1]==h and image[2]==k
    return image

def chain(q):
    d=min(q*q,2**q-1)
    group=range(2**q)
    beta=[alpha(i,q) for i in group]
    assert len(set(beta))==len({i^beta[i] for i in group})==len(group)
    score={(x,x^s,x^beta[s]):1<<s for s in range(d+1) for x in group}
    assert sum(score[x,x,x] for x in group)==len(group)
    # Active alphabets on first, variable suffix, and fixed final copies.
    allowed=[(set(range(4)),)*3]+[tuple({b,b^4} for b in c)]*(q-2)+[tuple({b} for b in c)]
    kept=[]
    for a in allowed:
        entries=[]
        for skip in range(3):
            good=[(x,w) for x,w in U if all(x[i] in a[i] for i in range(3) if i!=skip)]
            assert all(x[skip] in a[skip] for x,w in good)
            entries.append(good)
        assert entries[0]==entries[1]==entries[2]
        kept.append(entries[0])
    assert prod(map(len,kept))==2*len(group)
    count=0
    for s in range(d):
        h=s^(s+1)
        f=linear(h,beta[h],q)
        shift=0,s,beta[s]
        def transport(i,x):
            mask=x[0]+sum(((v^c[i])>>2)<<(2+j) for j,v in enumerate(x[1:-1]))
            return f[mask]^shift[i]
        records=[]
        for inputs in product(*kept):
            x,w=zip(*inputs)
            words=tuple(zip(*x))
            out=tuple(transport(i,word) for i,word in enumerate(words))
            value=prod(w)*(-1)**(q-1)
            branch=s if value==2 else s+1
            assert value in [2,-1] and out[1]==out[0]^branch and out[2]==out[0]^beta[branch]
            records.append((words,out,value))
        assert len({out for _,out,_ in records})==2*len(group)
        for i in range(3):
            # Each coefficient of a completely arbitrary new site matrix.
            coeff=defaultdict(int)
            for words,out,v in records:
                for y in group:
                    at=out[:i]+(y,)+out[i+1:]
                    coeff[words[i],y]+=v*score.get(at,0)
            assert len(coeff)==len(group)**2 and not any(coeff.values())
            count+=len(coeff)
    return d,count

def radix(q,k,n,R):
    H=k*q
    B=1<<H
    assert H*(n-1)<=min(q*q,2**q-1) and 1<=R<=B**n
    digits=[R//B**j%B for j in range(n-1)]+[R//B**(n-1)]
    assert max(digits)<=B
    # In the lane basis, lift zero is congruent to a combination of catalogue terms.
    # The other lifts are B U_(Hj) - U_(H(j+1)).
    coeff=[0]*(H*(n-1)+1)
    for j,d in enumerate(digits): coeff[H*j]=d
    k0=R
    for t in range(len(coeff)-1):
        assert (k0-coeff[t])%2==0
        k0=(k0-coeff[t])//2
    assert k0==coeff[-1]
    out=digits.copy()
    for j in reversed(range(n-1)):
        a=out[j+1]
        out[j]+=B*a
        out[j+1]-=a
        assert B*(2**(H*j))==2**(H*(j+1))
    assert out==[R]+[0]*(n-1)

if __name__=="__main__":
    direct=[(tuple((v^c[i])//4 for i,v in enumerate(x)),w) for x,w in U
            if all(v^c[i] in {0,4} for i,v in enumerate(x))]
    assert direct==[((0,0,0),-1),((1,1,1),-1)]
    for q in range(2,7):
        d,count=chain(q)
        print(f"q={q} D={d} all {count} active coefficients of one-site changes vanish")
    t=0
    for q,k,n in [(2,1,2),(3,1,2),(4,1,4),(5,2,2),(8,8,2),(32,8,4)]:
        N=1<<(q*k*n)
        cases=range(1,N+1) if N<=65536 else [1,2,3,N//3,N//2,N-1,N]
        for R in cases:
            radix(q,k,n,R)
            t+=1
    print("Verified",t,"radix reconstructions, including exact endpoints. Direct restriction verified.")
