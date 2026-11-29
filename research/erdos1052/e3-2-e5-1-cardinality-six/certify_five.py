from forced_profiles import solve
from closure_certificate import refined_bound, unresolved
import support_certificate as sc

if __name__ == '__main__':
    worst=0; row=None; count=0; refined=0; split=0; bad=[]
    for R in sc.profiles(4):
        count+=1;v=sc.bound(R)
        if unresolved(v):
            refined+=1;v=refined_bound(R)
        if unresolved(v):
            split+=1
            assert R[:3] == (11,17,19)
            v=solve(R)
            print('split',R,v,flush=True)
        if unresolved(v):bad.append((v,R))
        if v>worst:worst=v;row=R
    print('profiles',count,'refined',refined,'split',split,'worst',worst,row,'remaining',bad)
