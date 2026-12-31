# gap -q verify.g ; needs smallgrp and ctbllib. Exact arithmetic. LO, HI, RES (optional) split the range.
if LoadPackage("smallgrp")<>true or LoadPackage("ctbllib")<>true then Error("packages");fi;
if not IsBound(LO) then LO:=6;HI:=60;RES:=0;MD:=1;fi;
isn:=function(n,pi) return ForAll(PrimeDivisors(n),p->p in pi);end;
core:=function(H,good) local a,M; a:=TrivialSubgroup(H);
 for M in NormalSubgroups(H) do if good(Size(M)) and Size(M)>Size(a) then a:=M;fi;od; return a;end;
quo:=function(H,N) if Size(N)=1 then return H;fi; return Image(NaturalHomomorphismByNormalSubgroup(H,N));end;
# G/O_{pi'pi}(G); fail if a step is empty (not pi-separable)
bar:=function(G,pi) local H,N; H:=quo(G,core(G,n->ForAll(PrimeDivisors(n),p->not p in pi)));
 if Size(H)=1 then return H;fi; N:=core(H,n->isn(n,pi)); if Size(N)=1 then return fail;fi; return quo(H,N);end;
cdt:=function(t,pi) local o,pos,R,I,x; o:=OrdersClassRepresentatives(t);
 pos:=Filtered([1..Length(o)],i->isn(o[i],pi)); R:=Set(List(Irr(t),c->ValuesOfClassFunction(c){pos}));
 SortBy(R,x->x[1]); I:=[]; # reducible partial characters are sums of ones of smaller degree
 for x in R do if I=[] or SolutionMat(I,x)=fail then Add(I,x);fi;od;
 if Length(I)<>Length(pos) then Error("basis");fi; return Set(List(I,x->x[1]));end;
DisplayCF:=function(G) local s; s:=CompositionSeries(G); return List([1..Length(s)-1],i->Size(s[i])/Size(s[i+1]));end;
cnt:=0;eq:=[];bad:=0;
for n in Filtered([LO..HI],m->m mod MD=RES and Length(PrimeDivisors(m))>1 and NumberSmallGroups(m)<1600) do
 for G in AllSmallGroups(n) do if not IsNilpotent(G) then
  for pi in Combinations(PrimeDivisors(n)) do if pi<>[] then
   H:=G;ch:=[G]; repeat H:=bar(H,pi); if H<>fail then Add(ch,H);fi; until H=fail or Size(H)=1;
   if H<>fail then # G is pi-separable; ch = successive quotients
    cnt:=cnt+1; cds:=List(ch,Y->cdt(CharacterTable(Y),pi)); c:=cds[1];
    l:=Number(ch,Y->ForAny(PrimeDivisors(Size(Y)),p->p in pi));
    for i in [1..Length(ch)-1] do if Size(ch[i+1])>1 and not Maximum(cds[i+1])<Maximum(cds[i]) then
      bad:=bad+1;Print("A FAILS ",IdGroup(G),pi,"\n");fi;od;
    if l>Length(c) then bad:=bad+1;Print("B FAILS ",IdGroup(G),pi,"\n");fi;
    if l>=2 and l=Length(c) then Add(eq,[IdGroup(G),pi,l]);fi;
    if Length(c)<=3 and ForAny(DisplayCF(G),m->not IsPrimeInt(m) and isn(m,pi)) then bad:=bad+1;Print("C FAILS ",IdGroup(G),pi,"\n");fi;
   fi;fi;od;fi;od;od;
Print("pairs (G,pi): ",cnt,"  failures: ",bad,"  equalities l=|cd|>=2: ",Length(eq),"  largest l there: ",Maximum(Concatenation([0],List(eq,x->x[3]))),"\n");
if RES=0 then for nm in ["A5","L2(8).3","L2(32).5","Sz(8).3","L3(4).3_2","L2(16).4","L2(27).3","L2(27).6","U3(4).4","L3(8).3","L2(25).2_2","A6.2_3"] do
 t:=CharacterTable(nm); if t=fail then Print(nm," no table\n");continue;fi;
 d:=PrimeDivisors(Size(t));
 u:=CharacterTable(SplitString(nm,".")[1]); q:=PrimeDivisors(Size(u));
 for pi in Combinations(d) do if IsSubset(pi,q) then Print("C ",nm," pi=",pi," cd=",cdt(t,pi),"\n");fi;od;od;fi;
QUIT;
