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

////////////////////////////////////////////////////////////////////////////////////
//////////////////////// IsomorphismClassesDieudonneModules ////////////////////////
////////////////////////////////////////////////////////////////////////////////////

local_order:=function(R,P,O,p)
// given an order R, the maximal order O and a maximal ideal P of R above p,
// returns the unique overorder S of R which is equal to R locally at P,
// and equal to O everywhere else.
   v:=Floor(Valuation(Index(O,R),p)/Valuation(Index(R,P),p)); // P^v*O < R
   S:=Order(ZBasis(R) cat ZBasis(P^v*R!!OneIdeal(O)));
   return S;
end function;

declare attributes IsogenyClassFq : WKICM_WR_SigmaBar;

glue_local_wks:=function(E,wk_pp,p)
// Given an order E, an associative array wk_pp indexed by maximal ideals P of E so that wk_pp[P] = WKICM(E_P)
// and a rational prime p contained in all P's, returns WKICM(E) by glueing the local info.
// Almost copy pasted from an old version of WkClasses.m of AlgEt.
// No attribute of AlgEt is set (WKICM, OverOrders, WKICM_bar): AlgEt v1.1.0 expects them sorted and
// complete, as computed by WKICM and PopulateWKICM_bar of AlgEt.
    pp:=[];
    pp_pows:=[];
    wk_pp_idls:=[];
    for P->wk in wk_pp do
        //P is a maximal ideal of E, wk = WKICM(E_P)
        wk_exps:=[];
        wk_idls:=[];
        for i in [1..#wk] do
            I:=wk[i];
            if not IsIntegral(I) then
                I:=SmallRepresentative(I); // I c E with small norm
            end if;
            k:=Floor(Valuation(Index(E,I),p)/Valuation(Index(E,P),p));
            Append(~wk_exps,k);
            Append(~wk_idls,I);
        end for;
        k_P:=Max(wk_exps);
        Pk:=P^k_P; // for every local representative I at P we have that Pk c I (locally)
        ZBasisLLL(Pk);
        Append(~pp,P);
        Append(~pp_pows,Pk);
        Append(~wk_pp_idls,wk_idls);
    end for;

    n:=#Keys(wk_pp);
    prod_j_ne_i:=[ ];
    for i in [1..n] do
        // coprime ideals, so we can use meet instead of *, which is faster
        prod:=&meet[ pp_pows[j] : j in [1..n] | j ne i ];
        ZBasisLLL(prod);
        Append(~prod_j_ne_i,prod);
    end for;

    for ip in [1..n] do
        for i in [1..#wk_pp_idls[ip]] do
            I:=(wk_pp_idls[ip][i]+pp_pows[ip])*prod_j_ne_i[ip];
            ZBasisLLL(I);
            wk_pp_idls[ip][i]:=I;
        end for;
    end for;

    tot:=&*[#x : x in wk_pp_idls]; perc_old:=0; iI:=0;
    wk_pp_idls:=CartesianProduct(wk_pp_idls);
    wk:=[];
    for I_Ps in wk_pp_idls do
        J:=&+[ I_Ps[ip] : ip in [1..n] ];
        // J satisfies: J = I_Ps[ip] locally at pp[ip] for every ip.
        assert2 forall{ ip : ip in [1..n] |
                                        (J+I_Ps[ip]) eq I_Ps[ip]+pp[ip]*(J+I_Ps[ip]) and
                                        (J+I_Ps[ip]) eq J+pp[ip]*(J+I_Ps[ip])};
        Append(~wk,J);
    end for;

    for I in wk do
        ZBasisLLL(I);
    end for;

    // asserts
    assert2 forall{ J : J in wk | Order(J) eq E };
    assert2 forall{ J : J in wk | not exists{I : I in wk | I ne J and IsWeakEquivalent(I,J) }  };
    // Until 2026-12-14 the attributes WKICM and OverOrders of E and WKICM_bar of the overorders were
    // populated here, with the overorders unsorted (bug B3 in the plan): removed, see the comment above.
    return wk;
end function;

intrinsic WeakEquivalenceClassMonoidWRSigmaBar(isog::IsogenyClassFq)->SeqEnum[AlgEtQIdl]
{Returns representatives of the weak equivalence classes of fractional WR-ideals, where WR is defined as in DieudonneAlgebraCommEndAlg. The local classes are computed only at one prime of WR above each prime of slope 0 of Z[F,V] at which WR is singular, and at the prime of slope in (0,1), if any: those at the other primes of slope 0 and at the primes of slope 1 are obtained with the Frobenius sigma and the complex conjugation bar, under which WR is stable. The local classes are then glued. The main algorithm does not use this intrinsic: it uses WKICM(WR) of AlgEt, which is faster. The output is stored in an attribute of isog; no attribute of WR is set.}
    // Until 2026-12-14 this intrinsic was called WeakEquivalenceClassMonoidWR and was used by the main
    // algorithm (slopes "all"). With AlgEt 3c3d11b, WKICM(WR) is faster on all the test classes: the
    // local classes saved by sigma and bar are a small part of the time, most of which is spent in the
    // gluing, done here with an old copy of the gluing of AlgEt.
    if not assigned isog`WKICM_WR_SigmaBar then
        _,_,_,_,A,_,OA,Delta_map,WR:=DieudonneAlgebraCommEndAlg(isog);
        PPs0,PPs01,PPs1:=PrimesOfSAbove_p(isog,WR);
        ff:=Conductor(WR);
        PPs0:=[PP:PP in PPs0|ff subset PP]; // the singular primes of WR of slope 0
        p:=CharacteristicFiniteField(isog);
        assert #PPs01 le 1;
        if #PPs0 eq 0 then
            // Early exit: sigma and bar do not save anything
            isog`WKICM_WR_SigmaBar:=WKICM(WR);
            return isog`WKICM_WR_SigmaBar;
        end if;
        local_wks:=AssociativeArray(); // to store the wkicm's above each prime

        // Slope in (0,1), if any.
        if #PPs01 eq 1 then
            PP:=PPs01[1];
            WR_PP:=local_order(WR,PP,OA,p);
            local_wks[PP]:=[WR!!I : I in WKICM(WR_PP)];
        end if;

        // Slope 0
        q:=FiniteField(isog);
        R:=ZFVOrder(isog);
        E:=DeligneAlgebra(isog);
        pi:=PrimitiveElement(E);
        pps:=PrimesAbove(p*R);
        pps0:=[P:P in pps|not pi in P and q/pi in P];
        sigma_computed:=false; // sigma on OA/ff is computed only when it is needed, see below
        PPs0_copy:=PPs0;
        for P in pps0 do
            // the singular primes of WR of slope 0 above P
            above_P:=[PP:PP in PPs0_copy|forall{x:x in Generators(P)|Delta_map(x) in PP}];
            for Q in above_P do
                Exclude(~PPs0_copy,Q);
            end for;
            if #above_P eq 0 then
                // WR is regular at the primes above P: there is nothing to glue at them. Until
                // 2026-12-14, above_P[1] below gave the error "Illegal null sequence" (bug B9 in the plan).
                continue;
            end if;
            PP:=above_P[1];
            WR_PP:=local_order(WR,PP,OA,p);
            local_wks[PP]:=[WR!!I : I in WKICM(WR_PP)];
            if #above_P gt 1 and not sigma_computed then
                // sigma permutes the primes in above_P transitively. Until 2026-12-14, sigma was computed
                // whenever gcd(a,f_P)>1 for some prime P of slope 0, also when WR is regular above P.
                OAff,mOAff,sigma:=SigmaOnQuotientOfOA(isog,OA!!ff);
                apply_sigma:=func<I|Ideal(WR,[z@mOAff@sigma@@mOAff:z in ZBasis(I)] cat ZBasis(ff))>;
                sigma_computed:=true;
            end if;
            above_P_sort:={PP};
            for i in [2..#above_P] do
                PP_old:=PP;
                PP:=apply_sigma(PP_old);
                Include(~above_P_sort,PP);
                assert forall{I:I in local_wks[PP_old]| ff subset I and I subset WR!!OneIdeal(OA)};
                local_wks[PP]:=[apply_sigma(I):I in local_wks[PP_old]];
            end for;
            assert2 Seqset(above_P) eq above_P_sort;
        end for;

        // Slope 1
        for PP in PPs0 do
            PPb:=BarOnIdeal(isog,PP);
            assert IsDefined(local_wks,PP);
            local_wks[PPb]:=[BarOnIdeal(isog,I): I in local_wks[PP]];
        end for;

        // Glueing the local data
        output:=glue_local_wks(WR,local_wks,p);

        assert3 #output eq #wk_test and 
                forall{I:I in output|exists{J:J in wk_test|IsWeaklyEquivalent(I,J)}}
                where wk_test:=WKICM(WR);
        isog`WKICM_WR_SigmaBar:=output;
    end if;
    return isog`WKICM_WR_SigmaBar;
end intrinsic;

/*
    
    SetDebugOnError(true);
    SetAssertions(2);

    AttachSpec("depends.spec");
    AttachSpec("spec");

    fld:="~/IsomClAbVarFqCommEndAlg/examples/";
    PP<x>:=PolynomialRing(Integers());
    check:=Split(Pipe("ls " cat fld,"r"));
    inputs:=[
    <x^6-3*x^4+2*x^3-12*x^2+64,"3.4.a_ad_c">,
    <x^6+2*x^5-x^4-6*x^3-4*x^2+32*x+64,"3.4.c_ab_ag">,
    <(x^2-2*x+4)*(x^2+2*x+4),"2.4.a_e">,
    <x^8+x^7+x^6+4*x^5-4*x^4+16*x^3+16*x^2+64*x + 256,"4.4.b_b_e_ae">,
    <x^8 - 6*x^7 + 18*x^6 - 36*x^5 + 68*x^4 - 144*x^3 + 288*x^2 - 384*x + 256,"4.4.ag_s_abk_cq">,
    <x^6 + 11*x^5 + 60*x^4 + 208*x^3 + 480*x^2 + 704*x + 512,"3.8.l_ci_ia">,
    <x^6 - x^5 - 3*x^4 + 45*x^3 - 27*x^2 - 81*x + 729,"3.9.ab_ad_bt">
    ];

    for input in inputs do
        h,file:=Explode(input);
        assert IsSquarefree(h);

        isog:=IsogenyClass(h);
        _,_,_,_,_,_,_,_,WR:=DieudonneAlgebraCommEndAlg(isog);
        t0:=Cputime();
        new:=#WeakEquivalenceClassMonoidWRSigmaBar(isog);
        t_new:=Cputime(t0);

        isog:=IsogenyClass(h);
        _,_,_,_,_,_,_,_,WR:=DieudonneAlgebraCommEndAlg(isog);
        t0:=Cputime();
        old:=#WKICM(WR);
        t_old:=Cputime(t0);

        test:=new eq old select "OK " else "ERR";

        p:=CharacteristicFiniteField(isog);
        q:=FiniteField(isog);
        a:=Ilog(p,q);
        R:=ZFVOrder(isog);
        E:=DeligneAlgebra(isog);
        pi:=PrimitiveElement(E);
        pps:=PrimesAbove(p*R);
        pps0:=[P:P in pps|not pi in P and q/pi in P];
        gnus:=[GCD(a,Ilog(p,Index(R,P))):P in pps0];
        
        printf "%o\tt_old=%o\tt_new=%o\tgnus_0=%o\t%o\n",test,t_old,t_new,gnus,file;
    end for;
       
*/

/* TESTS

    printf "### Testing WeakEquivalenceClassMonoidWRSigmaBar:";
    //AttachSpec("depends.spec"); AttachSpec("spec");
    SetAssertions(2);
    PP<x>:=PolynomialRing(Integers());
    // 3.4.a_ad_c and 3.4.c_ab_ag: WR has a singular prime of slope 0, so sigma, bar and the gluing of this
    // file are used (otherwise WeakEquivalenceClassMonoidWRSigmaBar calls WKICM(WR)). The third class (q=9)
    // has a prime of slope 0 of Z[F,V] above which WR is regular, which gave an error until 2026-12-14
    // (bug B9). The output is compared with WKICM(WR) of AlgEt, computed in a new isogeny class: the
    // numbers of classes, and the indices of their multiplicator rings in OA. No attribute of WR is set.
    for h in [ x^6-3*x^4+2*x^3-12*x^2+64, x^6+2*x^5-x^4-6*x^3-4*x^2+32*x+64,
               x^8-2*x^7+20*x^6-22*x^5+198*x^4-198*x^3+1620*x^2-1458*x+6561 ] do
        isog:=IsogenyClass(h);
        _,_,_,_,_,_,OA,_,WR:=DieudonneAlgebraCommEndAlg(isog);
        wk:=WeakEquivalenceClassMonoidWRSigmaBar(isog);
        assert not assigned WR`OverOrders;
        isog_test:=IsogenyClass(h);
        _,_,_,_,_,_,OA_test,_,WR_test:=DieudonneAlgebraCommEndAlg(isog_test);
        wk_test:=WKICM(WR_test);
        assert #wk eq #wk_test;
        assert Sort([ Index(OA,MultiplicatorRing(I)) : I in wk ]) eq
               Sort([ Index(OA_test,MultiplicatorRing(I)) : I in wk_test ]);
        printf ".";
    end for;
    SetAssertions(1);
    printf " all good!";
*/
