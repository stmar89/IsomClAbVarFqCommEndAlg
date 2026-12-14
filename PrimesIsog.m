/* vim: set syntax=magma : */

/////////////////////////////////////////////////////
// Stefano Marseglia, stefano.marseglia89@gmail.com
// https://stmar89.github.io/index.html
// 
// Distributed under the terms of the GNU Lesser General Public License (L-GPL)
//      http://www.gnu.org/licenses/
// 
// This program is free software; you can redistribute it and/or modify
// it under the terms of the GNU Lesser General Public License as published by
// the Free Software Foundation; either version 3.0 of the License, or
// (at your option) any later version.
// 
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU Lesser General Public License for more details.
//
// You should have received a copy of the GNU Lesser General Public License
// along with this program; if not, write to the Free Software
// Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301  USA
// 
// Copyright 2024, S. Marseglia
/////////////////////////////////////////////////////

declare attributes IsogenyClassFq : SingPrimesOfZFVAwayFrom_p,
                                    PlacesOfQFAbove_p,
                                    SortPlacesOfQFAbove_p,
                                    UniformizersInQFAt_p,
                                    PrimesOfZFVAbove_p,
                                    PlacesOfDieudonneAlgebraAbove_p,
                                    PlacesOfDieudonneAlgebraSortedBySigmaAbove_p;

declare attributes AlgEtQOrd :      PrimesOfSAbove_p;

declare attributes AlgEtQIdl :      Slope;

/////////////////////////////////////////////////////////////////////////
/////////////////////// Primes in Deligne Algebra ///////////////////////
/////////////////////////////////////////////////////////////////////////

intrinsic SingPrimesOfZFVAwayFrom_p(isog:IsogenyClassFq)->SeqEnum[AlgEtQIdl]
{Returns the singular maximal ideals of the ZFVOrder of isog which do not contian p.}
    if not assigned isog`SingPrimesOfZFVAwayFrom_p then
        p:=CharacteristicFiniteField(isog);
        isog`SingPrimesOfZFVAwayFrom_p:=[ L : L in SingularPrimes(ZFVOrder(isog)) | not p in L ];
    end if;
    return isog`SingPrimesOfZFVAwayFrom_p;
end intrinsic;

intrinsic PrimesOfZFVAbove_p(isog:IsogenyClassFq)->SeqEnum[AlgEtQIdl],SeqEnum[AlgEtQIdl],SeqEnum[AlgEtQIdl]
{Returns 3 sequences of maximal ideals of the ZFVOrder of isog consisting, respectively, of the maximal ideals of slope 0, slope in the open interval (0,1) and slope 1, where here with slope of P we mean the slope of any maximal ideal of the maximal order containing P.} 
    if not assigned isog`PrimesOfZFVAbove_p then
        ppOE_0,ppOE_01,ppOE_1:=PlacesOfQFAbove_p(isog);
        R:=ZFVOrder(isog);
        oR:=OneIdeal(R);
        ppR_0:=Setseq({ oR meet (R!!P) : P in ppOE_0 });
        ppR_01:=Setseq({ oR meet (R!!P) : P in ppOE_01 });
        ppR_1:=Setseq({ oR meet (R!!P) : P in ppOE_1 });
        assert #ppR_01 le 1 and ((#ppR_01 eq 0) eq (IsOrdinary(isog)));
        isog`PrimesOfZFVAbove_p:=<ppR_0,ppR_01,ppR_1>;
    end if;
    return Explode(isog`PrimesOfZFVAbove_p);
end intrinsic;

intrinsic PlacesOfQFAbove_p(isog:IsogenyClassFq)->SeqEnum[AlgEtQIdl],SeqEnum[AlgEtQIdl],SeqEnum[AlgEtQIdl]
{Returns a triple of sequences containing the maximal ideals with slope equal to 0, in (0,1), equal to 1, respectively} 
    if not assigned isog`PlacesOfQFAbove_p then
        p:=CharacteristicFiniteField(isog);
        places_E:=PlacesAboveRationalPrime(Algebra(ZFVOrder(isog)),p); //unsorted
        plE_sl0:=[];     //slope=0
        plE_sl_in01:=[]; //slope in (0,1)
        plE_sl1:=[];     //slope=1
        for P in places_E do
            sl:=Slope(P);
            if sl eq 0 then
                Append(~plE_sl0,P);
            elif sl eq 1 then
                Append(~plE_sl1,P);
            else
                Append(~plE_sl_in01,P);
            end if;
        end for;
        isog`PlacesOfQFAbove_p:=<plE_sl0,plE_sl_in01,plE_sl1>;
    end if;
    return Explode(isog`PlacesOfQFAbove_p);
end intrinsic;

//////////////////////////////////////////////////////////////////////////////////////
/////////////////////// Uniformizers of Deligne Algebra above p///////////////////////
//////////////////////////////////////////////////////////////////////////////////////

intrinsic UniformizersInQFAt_p(isog::IsogenyClassFq,nus::SeqEnum[AlgEtQIdl])->SeqEnum[AlgEtQElt]
{Given an isogeny class isog and a sequence of places nus of the DeligneAlgebra, returns a sequence of uniformizers t_nu of each place nu in nus such that t_nu is a unit modulo every other place above p.}
    if not assigned isog`UniformizersInQFAt_p then
        isog`UniformizersInQFAt_p:=AssociativeArray();
        pl0,pl01,pl1:=PlacesOfQFAbove_p(isog);
        all_pl:=pl0 cat pl01 cat pl1;
        all_unif:=Uniformizers(all_pl);
        for inu->nu in all_pl do
            nu_Hash:=myHash(nu);
            isog`UniformizersInQFAt_p[nu_Hash]:=all_unif[inu];
        end for;
    end if;
    return [isog`UniformizersInQFAt_p[nu_Hash]:nu_Hash in [myHash(nu):nu in nus]];
end intrinsic;

///////////////////////////////////////////////////////////////////////////
/////////////////////// Places of Dieudonne Algebra ///////////////////////
///////////////////////////////////////////////////////////////////////////

intrinsic PlacesOfDieudonneAlgebraAbovePlaceOfQF(isog::IsogenyClassFq,nu::AlgEtQIdl)->SeqEnum[AlgEtQIdl]
{Returns the places of the DieudonneAlgebra of isog above a the given place nu of the DeligneAlgebra.}
    if not assigned isog`PlacesOfDieudonneAlgebraAbove_p then
        isog`PlacesOfDieudonneAlgebraAbove_p:=AssociativeArray();
    end if;
    nu_Hash:=myHash(nu);
    if not IsDefined(isog`PlacesOfDieudonneAlgebraAbove_p,nu_Hash) then
        _,_,_,_,A,_,_,Delta_map:=DieudonneAlgebraCommEndAlg(isog);
        OA:=MaximalOrder(A);
        isog`PlacesOfDieudonneAlgebraAbove_p[nu_Hash]:=PrimesAbove(Ideal(OA,[Delta_map(z):z in ZBasis(nu)]));
    end if;
    return isog`PlacesOfDieudonneAlgebraAbove_p[nu_Hash];
end intrinsic;

intrinsic PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog::IsogenyClassFq,nu::AlgEtQIdl)->SeqEnum[AlgEtQIdl]
{Returns the places of the DieudonneAlgebra of isog above a the given place nu of the DeligneAlgebra, sorted by the action of the Frobenius automorphism sigma.}
    if not assigned isog`PlacesOfDieudonneAlgebraSortedBySigmaAbove_p then
        isog`PlacesOfDieudonneAlgebraSortedBySigmaAbove_p:=AssociativeArray();
    end if;
    nu_Hash:=myHash(nu);
    if not IsDefined(isog`PlacesOfDieudonneAlgebraSortedBySigmaAbove_p,nu_Hash) then
        is_st,nub:=IsConjugateStable(nu);
        nub_Hash:=myHash(nub);
        if not is_st and IsDefined(isog`PlacesOfDieudonneAlgebraSortedBySigmaAbove_p,nub_Hash) then
           isog`PlacesOfDieudonneAlgebraSortedBySigmaAbove_p[nu_Hash]:=[BarOnIdeal(isog,P):P in isog`PlacesOfDieudonneAlgebraSortedBySigmaAbove_p[nub_Hash]];
        else
            _,_,_,_,A,_,_,Delta_map:=DieudonneAlgebraCommEndAlg(isog);
            // When we construct the WR{F,V}-ideals with maximal endomorphism ring,
            // we are assuming that the primes of A above each given place are sorted according to 
            // the action of sigma, as Waterhouse does. This does not make a difference if g_P is 1 or 2, 
            // like in all the examples in the paper.
            // More precisely, we will sort the ideal by [sigma^(g-1)(PP0),...,sigma(PP0),PP0],
            // where PP0 is an arbitrarily chosen ideal.
            pp:=PlacesOfDieudonneAlgebraAbovePlaceOfQF(isog,nu); //unsorted
            gP:=#pp;
            if gP gt 2 then
                // the following does nothing if gP is 1 or 2
                PP:=&*pp;
                Q,mQ,sigma:=SigmaOnQuotientOfOA(isog,PP);
                PP0:=pp[1];
                gens:=[mQ(x):x in Generators(PP0)];
                output:=[PP0];
                for i in [1..gP-1] do
                    gens:=[sigma(x):x in gens];
                    assert exists(PP_next){id:id in pp|forall{x:x in gens|x@@mQ in id}};
                    Append(~output,PP_next);
                end for;
                Reverse(~output);
                assert {myHash(id):id in pp} eq {myHash(id):id in output};
                assert #output eq gP;
            else
                output:=pp;
            end if;
            isog`PlacesOfDieudonneAlgebraSortedBySigmaAbove_p[nu_Hash]:=output;
        end if;
    end if;
    return isog`PlacesOfDieudonneAlgebraSortedBySigmaAbove_p[nu_Hash];
end intrinsic;

intrinsic PrimesOfSAbove_p(isog::IsogenyClassFq,S::AlgEtQOrd)->SeqEnum[AlgEtQIdl],SeqEnum[AlgEtQIdl],SeqEnum[AlgEtQIdl]
{Given an order S in the DieudonneAlgebra of the isogeny class isog over a finite field of charateristic p returns three sequences consisting of the pries of S above p of slope equal to 0, in (0,1), equalt to 1, respetively.}
    if not assigned S`PrimesOfSAbove_p then
        oneS:=OneIdeal(S);
        pp0,pp01,pp1:=PlacesOfQFAbove_p(isog); 
        PP0:=Setseq(&join[{oneS meet (S!!Q):Q in PlacesOfDieudonneAlgebraAbovePlaceOfQF(isog,nu)}:nu in pp0]);
        PP01:=Setseq(&join[{oneS meet (S!!Q):Q in PlacesOfDieudonneAlgebraAbovePlaceOfQF(isog,nu)}:nu in pp01]);
        PP1:=Setseq(&join[{oneS meet (S!!Q):Q in PlacesOfDieudonneAlgebraAbovePlaceOfQF(isog,nu)}:nu in pp1]);
        assert2 forall{P : P in PP0 | IsPrime(P)};
        assert2 forall{P : P in PP01 | IsPrime(P)};
        assert2 forall{P : P in PP1 | IsPrime(P)};
        S`PrimesOfSAbove_p:=<PP0,PP01,PP1>;
    end if;
    return Explode(S`PrimesOfSAbove_p);
end intrinsic;

////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////// Slopes of Primes ///////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////

intrinsic Slope(P::AlgEtQIdl : CheckMaximal:=true)->FldRatElt
{Given a maximal ideal P of the maximal order of the commutative endomorphism algebra E=Q[pi] of abelian varieties over Fq, with q=p^a, it returns the slope of P, which is defined as val_P(pi)/(a*e_P) where val_P(pi) is the valuation of pi at P and e_P is the ramification index of P.
If the vararg CheckMaximal is set to false, the instrinsic will accept as input also a P is a maximal ideal of a non-maximal order and return val_PP(pi)/(a*e_PP) where PP is a maximal ideal of the maximal order above P. If the output is not 0 or 1, then it is not well defined: it will be a rational number in the open interval (0,1), but the exact value might depend on the choice of PP above P.}
    if not assigned P`Slope then
        require IsPrime(P) : "The ideal is not a maximal ideal.";
        S:=Order(P);
        if CheckMaximal then
            require IsMaximal(S) : "The ideal is not a maximal ideal of the maximal order. You might want to set the VarArg CheckMaximal to false.";
        end if;
        E:=Algebra(P);
        pi:=PrimitiveElement(E);
        h:=DefiningPolynomial(E);
        g:=Degree(h) div 2;
        t,q:=IsPower(ConstantCoefficient(h),g);
        assert t;
        t,p,a:=IsPrimePower(q);
        assert t;
        if not IsMaximal(S) then
            t:=exists(PP){ PP : PP in PlacesAboveRationalPrime(E,p) | OneIdeal(S) meet S!!PP eq P};
            assert t;
            P`Slope:=$$(PP);
        else
            val_pi:=Valuation(pi,P);
            eP:=RamificationIndex(P);
            P`Slope:=val_pi/(a*eP);
        end if;
    end if;
    return P`Slope;
end intrinsic;

/////////////////////////////////////////////////////////////////////////
/// Sort Primes in Deligne Algebra according to BarOnA and rho //////////
/////////////////////////////////////////////////////////////////////////

intrinsic SortPlacesOfQFAbove_p(isog:IsogenyClassFq)->SeqEnum,SeqEnum[AlgEtQIdl],SeqEnum[AlgEtQIdl]
{Returns the places of the DeligneAlgebra above p divided into three sequences conj_pairs,rho_id,rho_notid where:
- conj_pairs consists of ordered pairs <nu,bar(nu)> which are not conjugate-stable;
- rho_id consists of conjugate-stable places nu such that the permutation rho on the places of the DieudonneAlgebra above nu induced by the CM-conjugation has order 1;
- rho_notid consists of conjugate-stable places nu such that the permutation rho has order 2.} 
    if not assigned isog`SortPlacesOfQFAbove_p then
        conj_pairs:=[];
        rho_id:=[];
        rho_notid:=[];
        nus0,nus01,nus1:=PlacesOfQFAbove_p(isog);
        conj_pairs cat:= [ <nu,ComplexConjugate(nu)> : nu in nus0];
        nus01_temp:=nus01;
        while #nus01_temp ne 0 do
            nu:=nus01_temp[1];
            test,nub:=IsConjugateStable(nu);
            if not test then
                Append(~conj_pairs,<nu,nub>);
                Exclude(~nus01_temp,nu);
                Exclude(~nus01_temp,nub);
            else
                PPs:=PlacesOfDieudonneAlgebraAbovePlaceOfQF(isog,nu);
                is_rho_id:=BarOnIdeal(isog,PPs[1]) eq PPs[1];
                if is_rho_id then
                    Append(~rho_id,nu);
                    assert2 forall{PP:PP in PPs| PP eq BarOnIdeal(isog,PP)};
                else
                    Append(~rho_notid,nu);
                    if GetAssertions() ge 2 then
                        gnu:=#PPs;
                        assert2 IsEven(gnu);
                        PPss:=PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu);
                        PPss:=PPss cat PPss;
                        assert2 forall{i:i in [1..gnu]|BarOnIdeal(isog,PPss[i]) eq PPss[i+(gnu div 2)]};
                    end if;
                end if;
                Exclude(~nus01_temp,nu);
            end if;
        end while;
        assert2 #test eq #Seqset(test) and Seqset(nus0 cat nus01 cat nus1) eq Seqset(test)
                where test:=&cat[[nu[1],nu[2]]:nu in conj_pairs] cat rho_id cat rho_notid;
        isog`SortPlacesOfQFAbove_p:=<conj_pairs,rho_id,rho_notid>;
    end if;
    return Explode(isog`SortPlacesOfQFAbove_p);
end intrinsic;

/*
    TESTS
    
    PP<x>:=PolynomialRing(Integers());
    SetAssertions(2);
    AttachSpec("depends.spec");
    AttachSpec("spec");
    all:=Split(Read("tests/weil_poly_sq_not_prime-ord-almord.txt"));
    for s in all do
        cc:=[StringToInteger(c):c in Split(s,"[,]")];
        g:=(#cc-1) div 2;
        q:=Round(cc[1]^(1/g));
        test,p,a:=IsPrimePower(q);
        if a lt 4 then
            h:=PP!cc;
            isog:=IsogenyClass(h);
            l1,l2,l3:=SortPlacesOfQFAbove_p(isog);
            #l1,#l2,#l3;
        end if;
    end for;






*/

/* TESTS

    printf "### Testing PrimesOfSAbove_p:";
    //AttachSpec("depends.spec"); AttachSpec("spec");
    SetAssertions(2);
    PP<x>:=PolynomialRing(Integers());
    // For every overorder S of WR, the primes of S above p of slope 0, (0,1) and 1 form a partition of the
    // primes of S above p. 3.4.a_ad_c has primes of all three kinds, x^4+16 is supersingular.
    for h in [ x^6-3*x^4+2*x^3-12*x^2+64, x^4+16 ] do
        isog:=IsogenyClass(h);
        p:=CharacteristicFiniteField(isog);
        _,_,_,_,_,_,_,_,WR:=DieudonneAlgebraCommEndAlg(isog);
        for S in OverOrders(WR) do
            p0,p01,p1:=PrimesOfSAbove_p(isog,S);
            pp:=PrimesAbove(p*OneIdeal(S));
            assert #p0+#p01+#p1 eq #pp and Seqset(p0 cat p01 cat p1) eq Seqset(pp);
        end for;
        printf ".";
    end for;
    SetAssertions(1);
    printf " all good!";
*/
