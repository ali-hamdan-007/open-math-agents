from closure_certificate import *
R0=(11,17,19,79)

def solve(R, depth=0,forced=(),absent=(),fixed=(),minimum=()):
    columns=(('p',13),('p',61),('e',19,2,4),('e',11,2,4),('p',103),('p',73),('p',487),('p',43),('p',67),('p',151),('p',127),('p',37),('p',331))
    v=refined_bound(R,forced,absent,fixed,minimum)
    if not unresolved(v):return v
    if depth==len(columns):
        print('left',R,forced,absent,fixed,minimum,v,flush=True);return v
    item=columns[depth];q=item[1]
    if item[0]=='p':
        a=solve(R,depth+1,forced+(q,),absent,fixed,minimum)
        b=solve(R,depth+1,forced,absent+(q,),fixed,minimum)
    else:
        a=solve(R,depth+1,forced,absent,fixed+((q,item[2]),),minimum)
        b=solve(R,depth+1,forced,absent,fixed,minimum+((q,item[3]),))
    return max(a,b)

if __name__=='__main__':
    import sys
    t=tuple(map(int,sys.argv[1:])) or R0
    print('result', t,solve(t))
