# relecteur.g -- programme independant du relecteur (ecrit sans lire verify.g).
# Tout est calcule a partir de la table de caracteres ordinaire.
#
# Principe pour I_pi(G) : par (F1) I_pi(G) est une base des fonctions de classe sur les pi-elements, et
# toute restriction psi^0 est combinaison entiere >= 0 de I_pi(G).  Donc psi^0 est irreductible ssi elle n'est pas
# dans l'espace engendre par les elements de I_pi(G) de degre strictement plus petit : l'algorithme glouton
# par degre croissant (test de rang) donne I_pi(G).  Rang calcule modulo un premier l = 1 mod exp(G),
# l ne divisant pas |G| ; mode EXACT (cyclotomiques) et verification entiere >= 0 pour les petits cas.
# G/N : on ne garde que les caracteres de noyau contenant N (tout pi-element de G/N se releve en pi-element).
#
# Usage : gap -q relecteur.g  avec, au prealable, BLOC:="demo"|"small"|"ctbl"|"prim"|"trans"|"build"|"mod"|"step1";PART:=0;NPART:=1;
LoadPackage("smallgrp",false);; LoadPackage("ctbllib",false);; LoadPackage("primgrp",false);; LoadPackage("transgrp",false);;
SizeScreen([200,50]);; BreakOnError:=false;;
if not IsBound(BLOC) then BLOC:="demo"; fi;
if not IsBound(PART) then PART:=0; fi;
if not IsBound(NPART) then NPART:=1; fi;
if not IsBound(TMAX) then TMAX:=100000; fi;   # ms

ST:=rec(groups:=0,pairs:=0,nontrivA:=0,failA:=0,failB:=0,failBstrict:=0,strictcases:=0,failC:=0,nonpisolv:=0,
  nonsolvpairs:=0,l3:=0,sharp:=0,countbad:=0,embedtests:=0,embedbad:=0,exact:=0,exactbad:=0,
  step1:=0,step1bad:=0,Dsmall:=0,maxl:=0,tablefail:=0,skipped:=0);;
HIST:=[];; SHARP:=[];; TIGHTC:=[];; L3:=[];;

IsPiNumber:=function(n,pi) return n=1 or IsSubset(pi,PrimeDivisors(n)); end;;

ModMap:=function(e,ord)        # E(e) -> element d'ordre e de GF(l)
  local l; l:=e+1; while l<1000 or not IsPrimeInt(l) or ord mod l=0 do l:=l+e; od;
  return rec(l:=l,e:=e,z:=PowerModInt(PrimitiveRootMod(l),(l-1)/e,l)); end;;
CycMod:=function(v,m,cache)
  local n,c,s,i,w,p;
  if IsInt(v) then return v*One(GF(m.l)); fi;
  p:=Position(cache[1],v); if p<>fail then return cache[2][p]; fi;
  n:=Conductor(v); c:=CoeffsCyc(v,n); w:=PowerModInt(m.z,m.e/n,m.l); s:=0;
  for i in [n,n-1..1] do s:=(s*w+c[i]) mod m.l; od;
  s:=s*One(GF(m.l)); Add(cache[1],v); Add(cache[2],s); return s; end;;

# glouton : liste de vecteurs (triee par degre) -> indices de la base
RGreedy:=function(vecs)
  local rows,piv,k,i,v,j,res,p;
  rows:=[];piv:=[];res:=[];
  for i in [1..Length(vecs)] do
    v:=ShallowCopy(vecs[i]);
    for j in [1..Length(rows)] do if not IsZero(v[piv[j]]) then v:=v-v[piv[j]]*rows[j]; fi; od;
    p:=PositionNonZero(v);
    if p<=Length(v) then Add(rows,v/v[p]); Add(piv,p); Add(res,i); fi;
    if Length(rows)=Length(v) then break; fi;
  od;
  return res; end;;

# prepare une table : caracteres tries par degre, ordres, noyaux, clotures normales
RPrep:=function(t)
  local r,irr,o,cl,i,m,cache;
  r:=rec(t:=t,size:=Size(t)); irr:=ShallowCopy(List(Irr(t),ValuesOfClassFunction));
  SortBy(irr,x->x[1]); r.irr:=irr; r.o:=OrdersClassRepresentatives(t); r.cs:=SizesConjugacyClasses(t);
  r.ker:=List(irr,x->Filtered([1..Length(x)],i->x[i]=x[1]));
  r.ncl:=[]; for i in [1..Length(r.o)] do
    cl:=Filtered(r.ker,k->i in k); if cl=[] then Add(r.ncl,[1]); else Add(r.ncl,Intersection(cl)); fi; od;
  m:=ModMap(Lcm(r.o),r.size); cache:=[[],[]]; r.m:=m;
  r.md:=List(irr,x->List(x,v->CycMod(v,m,cache)));
  return r; end;;
ROrd:=function(r,N) return Sum(r.cs{N}); end;;
RProd:=function(r,N,x)       # sous-groupe normal engendre par N et la classe x
  local k; k:=Filtered(r.ker,k->IsSubset(k,N) and x in k); return Intersection(k); end;;
RCore:=function(r,N,pi)     # M/N = O_pi(G/N)
  local M,x,P,n; M:=N; n:=ROrd(r,N);
  for x in [1..Length(r.o)] do if not x in M then
    P:=RProd(r,N,x);
    if IsPiNumber(ROrd(r,P)/n,pi) then M:=Intersection(Filtered(r.ker,k->IsSubset(k,M) and x in k)); fi; fi; od;
  return M; end;;
# indices (dans r.irr) d'un ensemble de representants de I_pi(G/N)
Ipi:=function(r,cls,N)
  local idx,g; idx:=Filtered([1..Length(r.irr)],i->IsSubset(r.ker[i],N));
  if N=[1] then g:=RGreedy(List(idx,i->r.md[i]{cls}));
     if Length(g)<>Length(cls) then return fail; fi;
  else g:=RGreedy(List(idx,i->r.md[i]{cls})); fi;
  return idx{g}; end;;

RAnalyze:=function(r,name,pi,opt)
  local all,cls,full,N,M,L,n,series,l,lastpi,I,cd,J,cdq,strict,pis,t,ex,B,c,mins,D,p,K,psolv,i,quot,x,sep,co;
  all:=Set(PrimeDivisors(r.size)); co:=Difference(all,pi); n:=Length(r.o); full:=[1..n];
  # suite superieure
  N:=[1]; series:=[]; l:=0; lastpi:=true; sep:=true; quot:=[];
  while N<>full do
    M:=RCore(r,N,co); L:=RCore(r,M,pi);
    if L=N then sep:=false; break; fi;
    if L<>M then l:=l+1; lastpi:=true; else lastpi:=false; fi;
    Add(quot,rec(N:=N,M:=M,L:=L)); N:=L;
  od;
  if not sep then return fail; fi;
  ST.pairs:=ST.pairs+1;
  cls:=Filtered(full,i->IsPiNumber(r.o[i],pi));
  I:=Ipi(r,cls,[1]); if I=fail then ST.countbad:=ST.countbad+1; Print("COUNT ",name,pi,"\n"); return fail; fi;
  cd:=Set(I,i->r.irr[i][1]);
  # pi-resolubilite
  N:=[1]; repeat x:=N; N:=RCore(r,N,co); for p in Intersection(pi,all) do N:=RCore(r,N,[p]); od; until N=x; psolv:=(N=full);
  # Theoreme A a chaque etage de la suite
  J:=cd;
  for x in quot do if x.L<>full then
    I:=Ipi(r,cls,x.L); cdq:=Set(I,i->r.irr[i][1]); ST.nontrivA:=ST.nontrivA+1;
    if not (Maximum(cdq)<Maximum(J) and IsSubset(J,cdq)) then ST.failA:=ST.failA+1; Print("FAIL A ",name,pi,J,cdq,"\n"); fi;
    J:=cdq; fi; od;
  if l>Length(cd) then ST.failB:=ST.failB+1; Print("FAIL B ",name,pi,cd,l,"\n"); fi;
  if (not lastpi) and l>=1 then ST.strictcases:=ST.strictcases+1; if l>Length(cd)-1 then ST.failBstrict:=ST.failBstrict+1; Print("FAIL B' ",name,pi,cd,l,"\n"); fi; fi;
  if not psolv then ST.nonpisolv:=ST.nonpisolv+1; if Length(cd)<=3 then ST.failC:=ST.failC+1; Print("FAIL C ",name,pi,cd,"\n"); fi;
     if Length(cd)=4 then Add(TIGHTC,[name,pi,cd]); fi; fi;
  if opt.nonsolv then ST.nonsolvpairs:=ST.nonsolvpairs+1; fi;
  ST.maxl:=Maximum(l,ST.maxl);
  if l>=3 then ST.l3:=ST.l3+1; Add(L3,[name,pi,l,cd]); fi;
  if l=Length(cd) and l>=2 then ST.sharp:=ST.sharp+1; if l>=3 or Length(SHARP)<15 then Add(SHARP,[name,pi,l,cd]); fi; fi;
  x:=First(HIST,h->h[1]=[l,Length(cd)]); if x=fail then Add(HIST,[[l,Length(cd)],1]); else x[2]:=x[2]+1; fi;
  # (F3) plongement I_pi(G/N) dans I_pi(G) pour N cloture normale quelconque (ni pi ni pi')
  if n<=opt.embed then
    B:=Ipi(r,cls,[1]); for N in Set(r.ncl) do if N<>[1] and N<>full then
      ST.embedtests:=ST.embedtests+1;
      for i in Ipi(r,cls,N) do if not ForAny(B,j->r.md[j]{cls}=r.md[i]{cls}) then ST.embedbad:=ST.embedbad+1; Print("EMBED ",name,pi,"\n"); fi; od; fi; od; fi;
  # verification exacte de (F1) : decomposition entiere >= 0
  if n<=opt.exact then
    I:=RGreedy(List(r.irr,v->v{cls})); ST.exact:=ST.exact+1;
    if Set(I,i->r.irr[i][1])<>cd or Length(I)<>Length(cls) then ST.exactbad:=ST.exactbad+1; Print("EXACT ",name,pi,"\n"); else
    B:=List(I,i->r.irr[i]{cls})^-1;
    for i in r.irr do c:=i{cls}*B; if not ForAll(c,y->IsInt(y) and y>=0) then ST.exactbad:=ST.exactbad+1; Print("F1 ",name,pi,"\n"); break; fi; od; fi; fi;
  # Theoreme C, etapes 1-2 : N unique normal minimal, non abelien, pi-groupe
  mins:=Filtered(Set(r.ncl),k->k<>[1]); mins:=Filtered(mins,k->not ForAny(mins,j->j<>k and IsSubset(k,j)));
  if Length(mins)=1 and Length(PrimeDivisors(ROrd(r,mins[1])))>1 and IsPiNumber(ROrd(r,mins[1]),pi) then
    D:=Set(Filtered(Ipi(r,cls,[1]),i->not IsSubset(r.ker[i],mins[1])),i->r.irr[i][1]);
    ST.step1:=ST.step1+1;
    if ForAny(PrimeDivisors(ROrd(r,mins[1])),p->ForAll(D,d->d mod p=0)) then ST.step1bad:=ST.step1bad+1; Print("STEP1 ",name,pi,D,"\n"); fi;
    if Length(D)<=2 then ST.Dsmall:=ST.Dsmall+1; Print("D ",name,pi,D,"\n"); fi; fi;
  return rec(l:=l,cd:=cd,psolv:=psolv); end;;

RRun:=function(t,name,opt)
  local r,pr,pi; r:=RPrep(t); pr:=PrimeDivisors(r.size); ST.groups:=ST.groups+1;
  opt.nonsolv:=not IsSolvableCharacterTable(t);
  for pi in Combinations(pr) do if pi<>[] or opt.exact>0 then RAnalyze(r,name,pi,opt); fi; od; end;;

RReport:=function() Print("== BLOC ",BLOC," part ",PART,"/",NPART,"\n",ST,"\n[l,|cd|] : ",SortedList(HIST),"\nSHARP ",SHARP,"\n|cd|=4 non pi-resoluble ",TIGHTC,"\nL3 (max 25) ",L3{[1..Minimum(25,Length(L3))]},"\n"); end;;

RadS:=function(g,pi) local h; h:=HallSubgroup(g,Intersection(PrimeDivisors(Size(g)),pi)); return Core(g,h); end;;   # O_pi, g resoluble
T0:=Runtime();; opt:=rec(embed:=40,exact:=14);;
if BLOC="demo" then
  RRun(CharacterTable(SymmetricGroup(4)),"S4",opt); RRun(CharacterTable(AlternatingGroup(5)),"A5",opt);
fi;
if BLOC="small" then     # petits groupes : tous si <= CAP par ordre, sinon echantillon regulier
  if not IsBound(CAP) then CAP:=60; fi; if not IsBound(NMAX) then NMAX:=600; fi; if not IsBound(NMIN) then NMIN:=6; fi;
  lst:=[];; for n in [NMIN..NMAX] do if Length(PrimeDivisors(n))>1 then k:=NumberSmallGroups(n);
     if k<=CAP then Append(lst,List([1..k],i->[n,i])); else Append(lst,List([1..CAP],i->[n,1+Int((i-1)*(k-1)/(CAP-1))])); fi; fi; od;
  for i in [1..Length(lst)] do if i mod NPART=PART then
    if Runtime()-T0>TMAX then ST.skipped:=ST.skipped+1; else
    g:=SmallGroup(lst[i]); if not IsNilpotentGroup(g) then if IsSolvableGroup(g) then g:=Image(IsomorphismPcGroup(g)); fi; RRun(CharacterTable(g),lst[i],opt); fi; fi; fi; od;
fi;
if BLOC="ctbl" then      # tables de ctbllib avec facteur non abelien, <= 90 classes
  names:=AllCharacterTableNames(IsDuplicateTable,false,NrConjugacyClasses,[2..90]);;
  for i in [1..Length(names)] do if i mod NPART=PART then
    if Runtime()-T0>TMAX then ST.skipped:=ST.skipped+1; else
    t:=CharacterTable(names[i]); if IsOrdinaryTable(t) and not IsSolvableCharacterTable(t) then
      # seulement s'il existe pi separant non trivialement, ou petite table
      RRun(t,names[i],opt); fi; fi; fi; od;
fi;
DoGroup:=function(g,name)
  local h,t; if IsSolvableGroup(g) then h:=Image(IsomorphismPcGroup(g)); else h:=g; fi;
  # Dixon-Schneider echoue parfois : on compte l'echec et on continue
  t:=CALL_WITH_CATCH(function() local u; u:=CharacterTable(h); Irr(u); return u; end,[]);
  if t[1]=true then RRun(t[2],name,opt); else ST.tablefail:=ST.tablefail+1; Print("TABLE KO ",name,"\n"); fi; end;;
if BLOC="prim" then      # groupes primitifs affines (resolubles ou non), ordre <= OMAX
  if not IsBound(OMAX) then OMAX:=120000; fi;
  if not IsBound(DEGS) then DEGS:=[7,8,9,11,13,16,19,25,27,29,31,32,49,59,61,64,81,121,125,169,243,256,289,343,361,625,841,961]; fi;
  k:=0; for d in DEGS do for i in [1..NrPrimitiveGroups(d)] do
    g:=PrimitiveGroup(d,i); if Size(g)<=OMAX and IsElementaryAbelian(Socle(g)) then k:=k+1; if k mod NPART=PART then
      if Runtime()-T0>TMAX then ST.skipped:=ST.skipped+1; else DoGroup(g,[d,i]); fi; fi; fi; od; od;
fi;
if BLOC="trans" then     # groupes transitifs (degre 12,15,16,18,20,21), echantillon
  if not IsBound(DEGS) then DEGS:=[12,15,18,20,21]; fi; if not IsBound(OMAX) then OMAX:=100000; fi; if not IsBound(STEP) then STEP:=7; fi;
  k:=0; for d in DEGS do for i in [1..NrTransitiveGroups(d)] do if i mod STEP=1 or d=12 then
    g:=TransitiveGroup(d,i); if Size(g)<=OMAX then k:=k+1; if k mod NPART=PART then
      if Runtime()-T0>TMAX then ST.skipped:=ST.skipped+1; else DoGroup(g,["T",d,i]); fi; fi; fi; fi; od; od;
fi;
# produit semi-direct V:H, V module irreductible (non trivial) de H sur GF(p)
SplitExts:=function(H,p,dmax,name)
  local res,m,d,M; res:=[]; M:=IrreducibleModules(H,GF(p),dmax);
  for m in M[2] do if Size(H)*p^m.dimension<=OMAX and not ForAll(m.generators,IsOne) then
      d:=SemidirectProduct(H,GroupHomomorphismByImagesNC(H,Group(m.generators),M[1],m.generators),GF(p)^m.dimension);
      Add(res,[d,[name,p,m.dimension]]); fi; od;
  return res; end;;
if BLOC="build" then
  S:=SymmetricGroup;; A:=AlternatingGroup;; C:=n->CyclicGroup(IsPermGroup,n);;
  W:=[]; Add(W,[WreathProduct(S(4),S(3)),"S4wrS3"]); Add(W,[WreathProduct(A(4),S(3)),"A4wrS3"]); Add(W,[WreathProduct(S(4),C(3)),"S4wrC3"]);
  Add(W,[WreathProduct(S(3),S(4)),"S3wrS4"]); Add(W,[WreathProduct(S(3),A(4)),"S3wrA4"]); Add(W,[WreathProduct(S(3),S(3)),"S3wrS3"]);
  Add(W,[WreathProduct(S(4),C(2)),"S4wrC2"]); Add(W,[WreathProduct(WreathProduct(C(2),C(3)),C(2)),"C2wrC3wrC2"]);
  Add(W,[WreathProduct(WreathProduct(S(3),C(2)),C(3)),"S3wrC2wrC3"]); Add(W,[WreathProduct(C(7),A(5)),"C7wrA5"]);
  Add(W,[DirectProduct(PrimitiveGroup(121,First([1..NrPrimitiveGroups(121)],i->Size(PrimitiveGroup(121,i))=14520)),S(4)),"11^2:SL25 x S4"]);
  Add(W,[DirectProduct(PSL(2,7),PrimitiveGroup(25,First([1..NrPrimitiveGroups(25)],i->Size(PrimitiveGroup(25,i))=600))),"L27 x 5^2:SL23"]);
  # sous-groupes de S4 wr S3 au-dessus du 2-sous-groupe normal 2^6 : 2-longueur 3 possible
  G:=WreathProduct(S(4),S(3)); for u in ConjugacyClassesSubgroups(G/PCore(G,2)) do Add(W,[u,"sub"]); od;
  hom:=NaturalHomomorphismByNormalSubgroup(G,PCore(G,2));
  W:=Concatenation(Filtered(W,w->w[2]<>"sub"),List(Filtered(W,w->w[2]="sub"),w->[w[1],"sub"]));
  k:=0; for w in W do k:=k+1; if k mod NPART=PART then if Runtime()-T0>TMAX then ST.skipped:=ST.skipped+1; else
    if w[2]="sub" then g:=PreImage(hom,Representative(w[1])); DoGroup(g,["2^6.sub",Size(g),k]); else DoGroup(w[1],w[2]); fi; fi; fi; od;
fi;
if BLOC="mod" then       # tours V:(petit groupe), ordre <= OMAX
  if not IsBound(HMAX) then HMAX:=96; fi; if not IsBound(HMIN) then HMIN:=12; fi; if not IsBound(OMAX) then OMAX:=20000; fi; k:=0;
  for n in [HMIN..HMAX] do if NumberSmallGroups(n)<=60 then for i in [1..NumberSmallGroups(n)] do k:=k+1; H:=SmallGroup(n,i);
    if k mod NPART=PART and not IsNilpotentGroup(H) and IsSolvableGroup(H) then
    if Runtime()-T0>TMAX then ST.skipped:=ST.skipped+1; else
      for p in [2,3,5,7] do for x in SplitExts(H,p,6,[n,i]) do DoGroup(x[1],x[2]); od; od; fi; fi; od; fi; od;
fi;
# Etapes 1 et 3 du theoreme A, partie sans hypothese absurde, sur les groupes resolubles avec O_{pi'}(G)=1, G<>O_pi(G) :
#  (i) G=FH, C=F^H=C_F(K) ; (ii) theta=(chi_H)^0 est dans I_pi(H) pour tout chi^0 dans I_pi(G/F) ;
#  (iii) pour tout constituant lambda de (1_C)^F il y a eta dans I_pi(G|lambda) avec theta constituant de eta_H ;
#  (iv) il existe un tel lambda non K-invariant si C est normal ; (v) si eta_H irreductible et eta sur lambda alors K fixe lambda.
if BLOC="step1" then
  if not IsBound(NMAX) then NMAX:=300; fi; ZZ:=rec(pairs:=0,bad:=0,trip:=0,irrH:=0);;
  ExIpi:=function(t,pi) local irr,cls; cls:=Filtered([1..NrConjugacyClasses(t)],i->IsPiNumber(OrdersClassRepresentatives(t)[i],pi));
    irr:=ShallowCopy(Irr(t)); SortBy(irr,x->x[1]); irr:=irr{RGreedy(List(irr,x->ValuesOfClassFunction(x){cls}))}; return [cls,irr]; end;;
  Bad:=function(s,x) ZZ.bad:=ZZ.bad+1; Print("BAD ",s,x,"\n"); end;;
  for n in [6..NMAX] do if Length(PrimeDivisors(n))>1 and NumberSmallGroups(n)<=60 then for i in [1..NumberSmallGroups(n)] do
    if Runtime()-T0<=TMAX then LASTN:=n; g:=SmallGroup(n,i); if IsSolvableGroup(g) and not IsNilpotentGroup(g) then
    for pi in Combinations(PrimeDivisors(n)) do if pi<>[] and pi<>PrimeDivisors(n) then
      co:=Difference(PrimeDivisors(n),pi);
      # O_pi(G) = intersection des conjugues d'un sous-groupe de Hall
      if Size(RadS(g,co))=1 then F:=RadS(g,pi); if Size(F)<n then ZZ.pairs:=ZZ.pairs+1;
        q:=NaturalHomomorphismByNormalSubgroup(g,F); U:=PreImage(q,RadS(Image(q),co)); K:=HallSubgroup(U,co); H:=Normalizer(g,K); C:=Intersection(F,H);
        if Size(K)=1 or Size(ClosureGroup(F,H))<>n or C<>Centralizer(F,K) then Bad("i",[n,i,pi]); fi;
        tg:=CharacterTable(g); th:=CharacterTable(H); tf:=CharacterTable(F);
        IG:=ExIpi(tg,pi); IH:=ExIpi(th,pi); BH:=List(IH[2],x->ValuesOfClassFunction(x){IH[1]});
        perm:=InducedClassFunction(TrivialCharacter(C),F); lams:=Filtered(Irr(tf),l->ScalarProduct(l,perm)<>0);
        stab:=List(lams,l->ForAll(GeneratorsOfGroup(K),k->l^k=l));
        if IsNormal(g,C) and not false in stab then Bad("iv",[n,i,pi]); fi;
        dec:=List(IG[2],e->SolutionMat(BH,ValuesOfClassFunction(RestrictedClassFunction(e,H)){IH[1]}));
        ov:=List(IG[2],e->List(lams,l->ScalarProduct(RestrictedClassFunction(e,F),l)<>0));
        for chi in Filtered(IG[2],e->IsSubset(KernelOfCharacter(e),F)) do
          th0:=SolutionMat(BH,ValuesOfClassFunction(RestrictedClassFunction(chi,H)){IH[1]}); s:=PositionNonZero(th0);
          if Sum(th0)<>1 then Bad("ii",[n,i,pi]); fi;
          for l in [1..Length(lams)] do ZZ.trip:=ZZ.trip+1; if not ForAny([1..Length(dec)],e->ov[e][l] and dec[e][s]>0) then Bad("iii",[n,i,pi]); fi; od; od;
        for e in [1..Length(dec)] do if Sum(dec[e])=1 then for l in [1..Length(lams)] do
          if ov[e][l] then s:=PositionNonZero(dec[e]); 
            # (v) sous l'hypothese de l'etape 3 : theta triviale sur K (automatique) et irreductible
            ZZ.irrH:=ZZ.irrH+1; if not stab[l] then Bad("v",[n,i,pi]); fi; fi; od; fi; od;
      fi; fi; fi; od; fi; fi; od; fi; od;
  Print(ZZ," arret a l ordre ",LASTN,"\n");
fi;
if BLOC="noms" then      # X presque simples avec pi' divisant |X:S| : etapes 1-2 du theoreme C hors du cas pi = tous
  for n in ["L2(32).5","Sz(8).3","L2(8).3","Sz(32).5","L3(2).2","A6.2^2","L2(16).4","L2(25).2^2","U3(4).4","L2(81).4","U3(8).3_1","L2(27).3","L2(27).6"] do
    t:=CharacterTable(n); if t=fail then Print("absente ",n,"\n"); else RRun(t,n,opt); fi; od;
  for w in [["L2(32).5","S4"],["Sz(8).3","S4"],["2^4:a8","A5"],["L2(32).5","L2(8).3"],["L2(32).5","s4"]] do
    if ForAll(w,x->CharacterTable(x)<>fail) then RRun(CharacterTableDirectProduct(CharacterTable(w[1]),CharacterTable(w[2])),w,opt); else Print("absente ",w,"\n"); fi; od;
fi;

if BLOC="step1" then Print(ZZ,"\n"); fi;
RReport();
QUIT;
