from itertools import combinations_with_replacement,product
for n in range(1,12):
 for es in combinations_with_replacement(range(1,8),n):
  if sum(es)!=11:continue
  for bs in product((0,1),repeat=n):
   if any(2*(e+2)+b>18 for e,b in zip(es,bs)):continue
   slack=4*sum(e*(e+b) for e,b in zip(es,bs))-204
   if slack<0:continue
   # For every two centers, their reflections compose to a translation.
   sizes=[2*(e+2)+b for e,b in zip(es,bs)]
   lower=max([0]+[sizes[i]+sizes[j]-18 for i in range(n) for j in range(i)])
   if lower>5 and 2*(lower-4)*(lower-5)>slack:continue
   print(es,bs,slack)
