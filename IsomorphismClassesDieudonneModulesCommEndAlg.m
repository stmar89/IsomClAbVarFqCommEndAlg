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

declare verbose Algorithm_1,3;
declare verbose Algorithm_2,3;

declare attributes IsogenyClassFq : DieudonneAlgebraCommEndAlg,
                                    ExponentsWType,
                                    ExponentsDual,
                                    WKICM_WR_slopes01;

////////////////////////////////////////////////////////////////////////////////////
/////////////////////////////////// Auxiliary //////////////////////////////////////
////////////////////////////////////////////////////////////////////////////////////

places_with_groups:=function(isog,slopes)
// Given an isogeny class isog and slopes in {"(0,1)","all"}, returns plA,idx,n_nu,plA_all where
// - plA is the sequence of places of the DieudonneAlgebra A above the places nu of the DeligneAlgebra of
//   the given slopes, sorted as everywhere else in this file: by nu first, and then by sigma.
//   This is the order used by ExponentsWType and ExponentsDual;
// - idx is a sequence such that plA[i] is above the idx[i]-th of these places nu;
// - n_nu is the number of these places nu;
// - plA_all is the sequence of places of A above all places nu above p, sorted in the same way.
    plE0,plE01,plE1:=PlacesOfQFAbove_p(isog);
    plE_all:=plE0 cat plE01 cat plE1;
    plE:=slopes eq "(0,1)" select plE01 else plE_all;
    groups:=[ PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu) : nu in plE ];
    plA:=[ P : P in grp, grp in groups ];
    idx:=[ j : P in groups[j], j in [1..#groups] ];
    plA_all:=[ P : P in PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu), nu in plE_all ];
    return plA,idx,#groups,plA_all;
end function;

optimal_shifts:=function(s,idx,n_nu)
// Given integers s[i], one for each place plA[i] as in places_with_groups, returns the sequence t with
// t[j]:=max{ s[i] : idx[i] eq j }. If s[i] is the difference between the valuations at plA[i] of the
// container J and of the extension to OA of a candidate C, then Delta(x)*C c J, for x in the
// DeligneAlgebra, if and only if v_nu_j(x) >= t[j] for every j.
// The choice v_nu_j(x) = t[j] minimizes the p-exponent of J/(Delta(x)*C).
    return [ Max([ s[i] : i in [1..#s] | idx[i] eq j ]) : j in [1..n_nu] ];
end function;

p_local_reduction:=function(J,Q,q,p)
// Given a fractional ideal J, a finite abelian p-group Q and a surjective map q:J->Q which is the
// quotient map by a lattice D, returns a function red, which given a sequence of elements of
// J_(p) = J \otimes Z_(p), returns their images in Q = J_(p)/D_(p).
// For z in J_(p), let N be a positive integer coprime to p such that N*z is in J. Then the image of
// z is N^-1*q(N*z), where N^-1 is the inverse of N modulo the exponent of Q.
    zbJ:=ZBasis(J);
    Minv:=Matrix(Rationals(),AbsoluteCoordinates(zbJ))^-1;
    imgs:=Matrix(Integers(),[ Eltseq(q(z)) : z in zbJ ]); // the rows are the images of zbJ in Q
    e:=Exponent(Q);
    red:=function(seq)
        if #seq eq 0 then
            return [ Q | ];
        end if;
        if e eq 1 then
            return [ Zero(Q) : z in seq ];
        end if;
        coords:=Matrix(Rationals(),AbsoluteCoordinates(seq))*Minv; // coordinates wrt zbJ
        out:=[ Q | ];
        for r in Rows(coords) do
            N:=LCM([ Denominator(c) : c in Eltseq(r) ]);
            assert N mod p ne 0; // the element is in J_(p)
            v:=Matrix(Integers(),1,Ncols(coords),Eltseq(N*r))*imgs;
            Append(~out,InverseMod(N,e)*(Q!Eltseq(v)));
        end for;
        return out;
    end function;
    return red;
end function;

wk_at_slopes:=function(isog,slopes)
// Given an isogeny class isog and slopes in {"(0,1)","all"}, returns a sequence of representatives of
// the weak equivalence classes of fractional WR-ideals if slopes is "all", and of fractional W'R-ideals,
// where ' denotes the part of slope in (0,1), if slopes is "(0,1)". In the second case the representatives
// are given as WR-ideals which are invertible at the places of A of slope 0 and 1.
    if slopes eq "(0,1)" then
        if not assigned isog`WKICM_WR_slopes01 then
            _,_,_,_,_,_,OA,_,WR:=DieudonneAlgebraCommEndAlg(isog);
            p:=CharacteristicFiniteField(isog);
            plA:=places_with_groups(isog,slopes);
            vprintf Algorithm_1,1 : "Defining WR_plE...";
            // We compute the W'_R-isomorphim classes of W'_R-ideals.
            k:=Valuation(Index(OA,WR),p);
            WR_plE:=Order( ZBasis(WR) cat ZBasis(OA!!&*[ P^(k*RamificationIndex(P)) : P in plA ]));
            vprintf Algorithm_1,1 : "done\n";
            vprintf Algorithm_1,1 : "[OA:WR] = %o\n",Index(OA,WR);
            vprintf Algorithm_1,1 : "[OA:WR_plE] = %o\n",Index(OA,WR_plE);
            isog`WKICM_WR_slopes01:=[ WR!!I : I in WKICM(WR_plE)];
        end if;
        return isog`WKICM_WR_slopes01;
    elif slopes eq "all" then
        // WKICM of AlgEt. Since AlgEt 3c3d11b it is faster than WeakEquivalenceClassMonoidWRSigmaBar (which uses
        // sigma and bar to compute fewer local classes, but glues them more slowly) on all the test classes
        // measured on 2026-12-14.
        _,_,_,_,_,_,_,_,WR:=DieudonneAlgebraCommEndAlg(isog);
        return WKICM(WR);
    end if;
end function;

////////////////////////////////////////////////////////////////////////////////////
//////////////////////// IsomorphismClassesDieudonneModules ////////////////////////
////////////////////////////////////////////////////////////////////////////////////

intrinsic ExponentsWTypeAtPlace(isog::IsogenyClassFq,nu::AlgEtQIdl)->SeqEnum[SeqEnum[RngIntElt]]
{Given an isogeny class isog and a place nu of the Deligne Algebra, one can represent the isomorphism classes of Dieudonne Modules with maximal endomorphism rings as OA\{F,V\}-ideal in the DieudonneAlgebra A. These ideals can be efficiently described as vectors of powers of uniformizers. In particular, the property of being F-V-stable can be checked using the exponents of this power representation, assuming that the maximal ideal of A above nu are sorted according to the action of sigma. This intrinsic returns a sequence of the exponents, each one represented as a sequence of integers, describing the nu-components the isomorphism classes of WR\{F,V\}-ideals with maximal endomorphism OE for nu such that F_nu=alpha_nu*sigma with alpha_nu of W-type.}
    // The combinatorics is taken from Waterhouse's paper
    p:=CharacteristicFiniteField(isog);
    a:=Ilog(p,FiniteField(isog));
    f_nu:=InertiaDegree(nu);
    g_nu:=GCD(a,f_nu); //q=p^a
    e_nu:=RamificationIndex(nu);
    pi:=PrimitiveElement(DeligneAlgebra(isog));

    exps:=[];
    cp:=CartesianProduct([ [0..e_nu] : i in [1..g_nu]]);
    for tup0 in cp do
        tup:=[ tup0[i] : i in [1..g_nu] ];
        if &+tup eq Integers()!(g_nu*Valuation(pi,nu)/a) then
            exp:=[ i eq 1 select 0 else Self(i-1) + tup[i-1] : i in [1..g_nu]];
            Append(~exps,exp);
            assert forall{e:e in exp|e ge 0};
        end if;
    end for;
    return exps;
end intrinsic;

intrinsic ExponentsWTypeDualAtPlace(isog::IsogenyClassFq,nu::AlgEtQIdl)->SeqEnum[SeqEnum[RngIntElt]]
{Given an isogeny class isog and a place nu of the Deligne Algebra, one can represent the isomorphism classes of Dieudonne Modules with maximal endomorphism rings as OA\{F,V\}-ideal in the DieudonneAlgebra A. These ideals can be efficiently described as vectors of powers of uniformizers. In particular, the property of being F-V-stable can be checked using the exponents of this power representation, assuming that the maximal ideal of A above nu are sorted according to the action of sigma. This intrinsic returns a sequence of the exponents, each one represented as a sequence of integers, describing the nu-components the isomorphism classes of WR\{F,V\}-ideals with maximal endomorphism OE for nu non-conjugate-stable such that F_bar(nu)=alpha_bar(nu)*sigma with alpha_bar(nu) of W-type.}
// NEW 20260728
    p:=CharacteristicFiniteField(isog);
    a:=Ilog(p,FiniteField(isog));
    f_nu:=InertiaDegree(nu);
    g_nu:=GCD(a,f_nu); //q=p^a
    e_nu:=RamificationIndex(nu);
    pi:=PrimitiveElement(DeligneAlgebra(isog));

    exps:=[];
    cp:=CartesianProduct([ [-e_nu..0] : i in [1..g_nu]]);
    for tup0 in cp do
        tup:=[ tup0[i] : i in [1..g_nu] ];
        if &+tup eq -Integers()!(g_nu*(e_nu-Valuation(pi,nu)/a)) then
            exp:=[ i eq 1 select 0 else Self(i-1) + tup[i-1] : i in [1..g_nu]];
            // OLD approach, more cumbersome...
            // exp:=Reverse([ i eq g_nu select 0 else Self(g_nu-i) - tup[i] : i in Reverse([1..g_nu])]);
            m:=Min(exp);
            exp:=[e-m: e in exp]; // make them all positive
            assert forall{e:e in exp|e ge 0};
            Append(~exps,exp);
        end if;
    end for;
    return exps;
end intrinsic;

intrinsic ExponentsConjStabRhoNotIdAtPlace(isog::IsogenyClassFq,nu::AlgEtQIdl)->SeqEnum[SeqEnum[RngIntElt]]
{Given an isogeny class isog and a place nu of the Deligne Algebra, one can represent the isomorphism classes of Dieudonne Modules with maximal endomorphism rings as OA\{F,V\}-ideal in the DieudonneAlgebra A. These ideals can be efficiently described as vectors of powers of uniformizers. In particular, the property of being F-V-stable can be checked using the exponents of this power representation, assuming that the maximal ideal of A above nu are sorted according to the action of sigma. This intrinsic returns a sequence of the exponents, each one represented as a sequence of integers, describing the nu-components the isomorphism classes of WR\{F,V\}-ideals with maximal endomorphism OE for nu conjugate-stable such that bar induces a permutation of order 2 on the places of A above nu. We asseume that F_nu=alpha_nu*sigma for alpha_nu=(1,...,1,bar(eps),p,...,p,p/eps) as describd in //TODO add ref to paper, or give details about eps
}
// NEW 20260728
    p:=CharacteristicFiniteField(isog);
    a:=Ilog(p,FiniteField(isog));
    f_nu:=InertiaDegree(nu);
    g:=GCD(a,f_nu); //q=p^a
    e_nu:=RamificationIndex(nu);
    pi:=PrimitiveElement(DeligneAlgebra(isog));
    assert IsEven(g); // If rho has order 2 then, g has to be even
    g2:=g div 2;

    exps:=[];
    // we get the following retrictions for n_i:
    // 0<=n_i<=e    for i=1,...,g2
    // -e<=n_i<=0   for i=g2+1,...,g
    // sum_i n_i=0
    cp:=[[0..e_nu]:i in [1..g2]] cat [[-e_nu..0]:i in [g2+1..g]];
    cp:=CartesianProduct(cp);
    for tup0 in cp do
        tup:=[ tup0[i] : i in [1..g] ];
        if &+tup eq 0 then // n_g = -sum_i n_i where n_i=exp[i+1]-exp[i]
            exp:=[ i eq 1 select 0 else Self(i-1) + tup[i-1] : i in [1..g]];
            m:=Min(exp);
            exp:=[e-m: e in exp]; // make them all positive
            assert forall{e:e in exp|e ge 0};
            Append(~exps,exp);
        end if;
    end for;
    return exps;
end intrinsic;

intrinsic ExponentsWType(isog::IsogenyClassFq,slopes::MonStgElt)->SeqEnum[SeqEnum[RngIntElt]]
{Given an isogeny class isog, one can represent the isomorphism classes of Dieudonne Modules with maximal endomorphism rings as OA\{F,V\}-ideal in the DieudonneAlgebra A. These ideals can be efficiently described as vectors of powers of uniformizers. In particular, the property of being F-V-stable can be checked using the exponents of this power representation, assuming that the maximal ideal of A above nu are sorted according to the action of sigma. This intrinsic returns a sequence of the exponents, each one represented as a sequence of integers, describing the isomorphism classes of WR\{F,V\}-ideals or WR'\{F',V'\}-ideals -- depending on whether slopes is "all" or "(0,1)" -- with maximal endomorphism ring OE.}
    require slopes in {"(0,1)","all"} : "Invalid parameter slopes";
    if not assigned isog`ExponentsWType or isog`ExponentsWType[2] ne slopes then
        plE0,plE01,plE1:=PlacesOfQFAbove_p(isog);
        if slopes eq "(0,1)" then
            plE:=plE01;;
        elif slopes eq "all" then
            plE:=plE0 cat plE01 cat plE1;
        end if;
        exps_nus:=[ExponentsWTypeAtPlace(isog,nu):nu in plE];
        exps_nus_cc:=CartesianProduct(exps_nus);
        exps_plE:=[];
        for cc in exps_nus_cc do
            Append(~exps_plE,&cat[ c : c in cc ]); 
        end for;
        isog`ExponentsWType:=<exps_plE,slopes>;
    end if;
    return isog`ExponentsWType[1];
end intrinsic;

intrinsic ExponentsDual(isog::IsogenyClassFq)->SeqEnum[SeqEnum[RngIntElt]]
{Given an isogeny class isog, one can represent the isomorphism classes of Dieudonne Modules with maximal endomorphism rings as OA\{F,V\}-ideal in the DieudonneAlgebra A. These ideals can be efficiently described as vectors of powers of uniformizers. In particular, the property of being F-V-stable can be checked using the exponents of this power representation, assuming that the maximal ideal of A above nu are sorted according to the action of sigma. This intrinsic returns a sequence of the exponents, each one represented as a sequence of integers, describing the isomorphism classes of WR\{F,V\}-ideals with maximal endomorphism ring OE. We assume that F and V are constructed to be compatible with duality. //TODO details about this compatibility
}
// NEW 20260728
    if not assigned isog`ExponentsDual then
        exps_nus:=AssociativeArray();
        conj_pairs,rho_id,rho_notid:=SortPlacesOfQFAbove_p(isog);
        for pair in conj_pairs do
            nu,nub:=Explode(pair);
            exps_nus[nu]:=ExponentsWTypeAtPlace(isog,nu);
            exps_nus[nub]:=ExponentsWTypeDualAtPlace(isog,nub);
        end for;
        for nu in rho_id do
            exps_nus[nu]:=ExponentsWTypeAtPlace(isog,nu);
        end for;
        for nu in rho_notid do
            exps_nus[nu]:=ExponentsConjStabRhoNotIdAtPlace(isog,nu);
        end for;

        plE0,plE01,plE1:=PlacesOfQFAbove_p(isog);
        plE:=plE0 cat plE01 cat plE1;
        assert #plE eq 2*#conj_pairs+#rho_id+#rho_notid;
        exps_nus:=[exps_nus[nu]:nu in plE]; // now the entries are sorted in the usual way.

        exps_nus_cc:=CartesianProduct(exps_nus);
        exps_plE:=[];
        for cc in exps_nus_cc do
            Append(~exps_plE,&cat[ c : c in cc ]); 
        end for;
        isog`ExponentsDual:=exps_plE;
    end if;
    return isog`ExponentsDual;
end intrinsic;

intrinsic WRIdealsWithFVStableExtensionToOA(isog::IsogenyClassFq,slopes::MonStgElt : dual:=false)->SeqEnum[AlgEtQIld]
{Given an isogeny class isog, if slopes is "all" then returns a sequence of fractional WR-ideals I whose extension I*OA to the maximal order OA of the DieudonneAlgebra A is stable by the action of F and V, modulo Delta-isomorphisms; if slopes is "(0,1)" then on the local-local part of the previously described output is returned.
//TODO describe dual
}
    require slopes in {"(0,1)","all"} : "Invalid parameter slopes";
    if dual then
        require slopes eq "all" : "When dual is true, we need to use all slopes";
    end if;

    _,_,_,_,_,_,OA,_,WR:=DieudonneAlgebraCommEndAlg(isog);
    p:=CharacteristicFiniteField(isog);

    plA:=places_with_groups(isog,slopes); // sorted by sigma !!!
    // We need now uniformizers for all places of A above places nu of QF.
    // Note: we cannot use Delta(t) for t a uniformizer at nu, because it will have 
    // valuation 1 at ALL places of A above nu. So when taking a product, we are modifing all
    // places above nu at the same time.
    // Currently, we are calling Uniformizers for places of A only here. If this changes, we might
    // want to make an intrinsic that stores them in some smart way...
    nice_unifs:=Uniformizers(plA);
    if not dual then
        exps_plE:=ExponentsWType(isog,slopes);
    elif dual then
        exps_plE:=ExponentsDual(isog);
    end if;

    vprintf Algorithm_1,2 : "F-V stable O_A' ideals = %o \n",StripWhiteSpace(Sprint(exps_plE));
    vprintf Algorithm_1,2 : "nice_unifs = %o\n",StripWhiteSpace(Sprint(PrintSeqAlgEtQElt(nice_unifs)));

    wk:=wk_at_slopes(isog,slopes);
    vprintf Algorithm_1,1 : "number of W_R'-isomorphism classes = %o\n",#wk;

    vprintf Algorithm_1,1 : "Computing candidates...";
    output:=[];
    for iI->I in wk do
        S:=MultiplicatorRing(I);
        J:=OA!!I;
        valsJ:=[ Valuation(J,P) : P in plA ];
        deltas:=[];
        for exps in exps_plE do
            assert #exps eq #plA;
            delta:=&*[nice_unifs[i]^(valsJ[i]-exps[i]) : i in [1..#plA]];
            assert2 forall{i:i in [1..#plA]|Valuation(delta,plA[i]) eq valsJ[i]-exps[i]};
            Append(~deltas,delta);
        end for;
        _,_,gammas:=UnitGroupQuotientAtSlopeFixedBySigma(isog,S,slopes);
        II:=[ ((d^-1)*g)*I : d in deltas, g in gammas ];
        vprintf Algorithm_1,2 : "\n\tiI = %3o  #deltas = %3o #gammas = %3o valsJ = %o",
                                 iI,#deltas,#gammas,StripWhiteSpace(Sprint(valsJ));
        vprintf Algorithm_1,3 : "\n\tvaluations of the of extensions O_A' of the ideals in II = %o",
                                 StripWhiteSpace(Sprint([[Valuation(OA!!ii,P):P in plA]:ii in II])); 
                                 // computing this info might take a lot of time.
        assert2 forall{ d : d in deltas | not IsZeroDivisor(d) };
        assert2 forall{ g : g in gammas | not IsZeroDivisor(g) };
        // the next test is very useful, but expensive.
        assert3 forall{ i : i in II | [Valuation(OA!!i,P):P in plA] in exps_plE };
        output cat:=II;
    end for;
    vprintf Algorithm_1,1 : "done\n";
    vprintf Algorithm_1,1 : "number of Delta'-isomorphism classes with FV-stable extension to O_A' = %o\n",#output;
    return output;
end intrinsic;

intrinsic PrecisionForFVStabilityTest(isog::IsogenyClassFq,J::AlgEtQIdl,slopes::MonStgElt : dual:=false)->RngIntElt
{Given an isogeny class isog, a fractional WR-ideal J which is an F-V-stable ideal of the maximal order OA of the DieudonneAlgebra A, and slopes equal to "(0,1)" or "all", returns the smallest integer m0 such that each Delta-isomorphism class of WR-ideals (or W'R-ideals, where ' denotes the part of slope in (0,1), if slopes is "(0,1)") whose extension to OA is F-V-stable has a representative I satisfying I c J and p^m0*J c I at every place of A of the given slopes. Hence, the F-V-stability of such representatives can be tested in the quotient J/p^m0*J at these places; see FVStableWRIdealsInQuotient. The integer m0 is given by the formula m0 = max ceil( (v_P(ff) + t_nu(P) - s_P)/e_P ), where the maximum is taken over the places P of A of the given slopes and over the exponents exps of the F-V-stable OA-ideals (returned by ExponentsWType, or by ExponentsDual if dual is true), ff is the conductor of WR, e_P is the ramification index of P, s_P = v_P(J) - exps_P, and t_nu(P) is the maximum of the s_Q for Q running over the places of A above the same place nu of the DeligneAlgebra as P. This follows from three facts: for an OA-ideal K, the inclusion K c I holds if and only if K c (I:OA); the units used to produce the representatives do not change the valuations of (I:OA); and v_P((I:OA)) - v_P(I*OA) <= v_P(ff) for every WR-ideal I, with equality for I=WR. In particular, the computation of m0 does not use the representatives of the weak equivalence classes of WR nor the units given by UnitGroupQuotientAtSlopeFixedBySigma.}
    require slopes in {"(0,1)","all"} : "Invalid parameter slopes";
    if dual then
        require slopes eq "all" : "When dual is true, we need to use all slopes";
    end if;
    _,_,_,_,_,_,OA,_,WR:=DieudonneAlgebraCommEndAlg(isog);
    require Order(J) eq WR : "J must be a fractional WR-ideal";
    plA,idx,n_nu:=places_with_groups(isog,slopes);
    require #plA gt 0 : "There are no places of the DieudonneAlgebra of the given slopes";
    JOA:=OA!!J;
    assert2 WR!!JOA eq J; // J is an OA-ideal
    jexp:=[ Valuation(JOA,P) : P in plA ];
    if not dual then
        exps_plE:=ExponentsWType(isog,slopes);
    else
        exps_plE:=ExponentsDual(isog);
    end if;
    ff:=OA!!Conductor(WR);
    vff:=[ Valuation(ff,P) : P in plA ];
    eP:=[ RamificationIndex(P) : P in plA ];
    vprintf Algorithm_2,2 : "valuations of the conductor of WR = %o\n",vff;
    m0:=0;
    for exps in exps_plE do
        s:=[ jexp[i]-exps[i] : i in [1..#plA] ];
        t:=optimal_shifts(s,idx,n_nu);
        m0:=Max([m0] cat [ Ceiling((vff[i]+t[idx[i]]-s[i])/eP[i]) : i in [1..#plA] ]);
    end for;
    return m0;
end intrinsic;

intrinsic FVStableWRIdealsInQuotient(isog::IsogenyClassFq,J::AlgEtQIdl,m0::RngIntElt,slopes::MonStgElt : dual:=false)->SeqEnum[AlgEtQIdl]
{Given an isogeny class isog, a fractional WR-ideal J which is an F-V-stable ideal of the maximal order OA of the DieudonneAlgebra A, an integer m0 at least PrecisionForFVStabilityTest(isog,J,slopes), and slopes equal to "(0,1)" or "all", returns representatives of the Delta-isomorphism classes of the WR\{F,V\}-ideals, or of the W'R\{F',V'\}-ideals, where ' denotes the part of slope in (0,1), if slopes is "(0,1)". These are the same Delta-isomorphism classes obtained by testing the F-V-stability of the output of WRIdealsWithFVStableExtensionToOA, but the candidates are never constructed in A: they are constructed and tested directly in the quotient Q=J/den_ideal returned by SemilinearOperatorsWType (or SemilinearOperatorsDualComp, if dual is true), which is called on J and m0. For each representative I of the weak equivalence classes of WR (or of W'R, if slopes is "(0,1)") and each exponent vector of an F-V-stable OA-ideal, the image B in Q of z*I is computed, for a single element z of A. For each unit g returned by UnitGroupQuotientAtSlopeFixedBySigma, the candidate is the image of B by the multiplication by g, which is an automorphism of Q. Only the candidates which are F-V-stable are lifted: the output ideals are the preimages in J of their images in Q. In particular, they are contained in J, they contain den_ideal, and they coincide with J at the places of A not of the given slopes and at the places not above p.}
    require slopes in {"(0,1)","all"} : "Invalid parameter slopes";
    if dual then
        require slopes eq "all" : "When dual is true, we need to use all slopes";
    end if;
    p:=CharacteristicFiniteField(isog);
    _,_,_,_,_,_,OA,_,WR:=DieudonneAlgebraCommEndAlg(isog);
    require Order(J) eq WR : "J must be a fractional WR-ideal";
    plA,idx,n_nu,plA_all:=places_with_groups(isog,slopes);
    require #plA gt 0 : "There are no places of the DieudonneAlgebra of the given slopes";

    // The quotient Q and the operators.
    // NB: they are stored in isog, so we check that they have been computed for J and (at least) m0.
    if not dual then
        Qm0,qm0,FQm0,VQm0,den_ideal,m0_Q,J_Q,slopes_Q:=SemilinearOperatorsWType(isog,J,m0,slopes);
        require slopes_Q eq slopes : "The semilinear operators stored in isog have been computed for other slopes";
    else
        Qm0,qm0,FQm0,VQm0,den_ideal,m0_Q,J_Q:=SemilinearOperatorsDualComp(isog,J,m0);
    end if;
    require m0_Q ge m0 and J_Q eq J : "The semilinear operators stored in isog have been computed for another J or for a smaller m0";
    assert IsPowerOf(#Qm0,p);

    if not dual then
        exps_plE:=ExponentsWType(isog,slopes);
    else
        exps_plE:=ExponentsDual(isog);
    end if;
    jexp:=[ Valuation(OA!!J,P) : P in plA ];
    // For each exps, the shifts t_nu at the places nu of the DeligneAlgebra such that the candidates with
    // extension to OA with valuations exps can be put inside J with the smallest p-exponent.
    shifts:=[ optimal_shifts([ jexp[i]-exps[i] : i in [1..#plA] ],idx,n_nu) : exps in exps_plE ];
    // Positions of the places plA in plA_all. If slopes is "all" then plA eq plA_all.
    pos:=[ Index(plA_all,P) : P in plA ];
    assert not 0 in pos;
    // We use uniformizers at all places of A above p. In this way, if slopes is "(0,1)", the elements z
    // below have no denominators at the places of slope 0 and 1, and the elements z*I lie in J_(p).
    unifs:=Uniformizers(plA_all);
    reduce:=p_local_reduction(J,Qm0,qm0,p);
    lifts_gens_Q:=[ Qm0.i@@qm0 : i in [1..Ngens(Qm0)] ];
    zb_den:=ZBasis(den_ideal);

    is_F_V_stable:=func< CQ | forall{ c : c in Generators(CQ) | FQm0(c) in CQ and VQm0(c) in CQ } >;

    lift:=function(CQ)
    // The preimage in J of the subgroup CQ of Q, as a fractional WR-ideal.
    // CQ is the image of a WR-ideal, so the preimage is spanned over ZZ by the lifts of the generators
    // of CQ and the ZBasis of den_ideal.
        gens:=[ (Qm0!c)@@qm0 : c in Generators(CQ) ] cat zb_den;
        MQ:=Matrix(Rationals(),AbsoluteCoordinates(gens));
        d:=LCM([ Denominator(c) : c in Eltseq(MQ) ]);
        I:=Ideal(WR,ChangeRing(d*MQ,Integers()),d : ZSpan:=true);
        ZBasisLLL(I);
        assert2 sub<Qm0 | [ qm0(z) : z in ZBasis(I) ]> eq CQ;
        return I;
    end function;

    wk:=wk_at_slopes(isog,slopes);
    vprintf Algorithm_2,1 : "number of W_R'-isomorphism classes = %o\n",#wk;
    vprintf Algorithm_2,2 : "Started checking for F-V stability in the quotient:";
    mults_gammas:=[]; // pairs <S, [multiplication by gamma on Qm0 : gamma in gammas]>
    output:=[];
    n_cand:=0;
    for iI->I in wk do
        S:=MultiplicatorRing(I);
        if not exists(iS){ k : k in [1..#mults_gammas] | mults_gammas[k][1] eq S } then
            _,_,gammas:=UnitGroupQuotientAtSlopeFixedBySigma(isog,S,slopes);
            assert2 forall{ g : g in gammas | g in OA and not IsZeroDivisor(g) };
            // the gammas are in OA, and J and den_ideal are OA-modules
            mults:=[ hom< Qm0->Qm0 | [ Qm0 | qm0(g*l) : l in lifts_gens_Q ] > : g in gammas ];
            Append(~mults_gammas,<S,mults>);
            iS:=#mults_gammas;
        end if;
        mults:=mults_gammas[iS][2];
        valsI:=[ Valuation(OA!!I,P) : P in plA_all ];
        vprintf Algorithm_2,2 : "\n\tiI = %3o  #exps = %3o #gammas = %3o ",iI,#exps_plE,#mults;
        for iexps->exps in exps_plE do
            // z has valuation exps_P + t_nu(P) - v_P(I*OA) at every P in plA and -v_P(I*OA) at the other
            // places above p. So z*I*OA has valuation exps_P + t_nu(P) at P in plA, and 0 at the other
            // places above p. In particular, z*I c J locally at p.
            w:=[ -v : v in valsI ];
            for i in [1..#plA] do
                w[pos[i]]+:=exps[i]+shifts[iexps][idx[i]];
            end for;
            z:=&*[ unifs[i]^w[i] : i in [1..#plA_all] ];
            B_gens:=Generators(sub<Qm0 | reduce([ z*b : b in ZBasis(I) ])>);
            for mult in mults do
                n_cand+:=1;
                CQ:=sub<Qm0 | [ mult(b) : b in B_gens ]>;
                if is_F_V_stable(CQ) then
                    vprintf Algorithm_2,2 : "y";
                    Append(~output,lift(CQ));
                else
                    vprintf Algorithm_2,3 : "n";
                end if;
            end for;
        end for;
    end for;
    vprintf Algorithm_2,2 : "\n";
    vprintf Algorithm_2,1 : "number of candidates tested in the quotient = %o, of which F-V-stable = %o\n",n_cand,#output;
    return output;
end intrinsic;

intrinsic IsomorphismClassesDieudonneModulesCommEndAlg(isog::IsogenyClassFq,slopes::MonStgElt : dual:=false , IncreaseMinimumPrecisionForSemilinearFVBy:=0, CandidatesInQuotient:=true)->SeqEnum[AlgEtQIdl]
{Given an isogeny class of abelian varieties over Fq with commutative endomorphism algebra returns representatives of the isomorphism classes of the local-local parts of the Dieudonné modules of the varieties. These representatives are given as fractional WR-ideals, where WR is defined as in DieudonneAlgebraCommEndAlg, which are stable under the action of semilinar operators F and V=pF^-1, where F has the Frobenius property and is of W-type. See the paper for the definitions. The action of F and V is computed on a quotient, whose size is determined by a precision parameter m. This m is calculated automatically to guarantee that the output of this function is correct, using PrecisionForFVStabilityTest. One can increase this parameter by setting the VarArg IncreaseMinimumPrecisionForSemilinearFVBy to a strinctly positive value. The operators can be recovered using SemilinearOperatorsWType. The second argument slopes can have values "(0,1)" or "all" and determined whether only the local-local part of the whole Dieudonne modules are computed. If the VarArg CandidatesInQuotient is true (default), the candidates are constructed and tested directly in the quotient, using FVStableWRIdealsInQuotient. If it is false, the candidates are constructed in the DieudonneAlgebra using WRIdealsWithFVStableExtensionToOA, they are scaled inside the container using DeltaScaleInside, which also determines the precision, and then they are tested in the quotient. The two methods return the same Delta-isomorphism classes, but possibly different representatives.
//TODO describe dual
}
    require IsSquarefree(isog) : "The Weil polynomial of the isogeny class needs to be squarefree.";
    require slopes in {"(0,1)","all"} : "Invalid parameter slopes";
    if dual then
        require slopes eq "all" : "When dual is true, we need to use all slopes";
    end if;

    plE0,plE01,plE1:=PlacesOfQFAbove_p(isog);
    _,_,_,_,_,_,OA,_,WR:=DieudonneAlgebraCommEndAlg(isog);
    if slopes eq "(0,1)" and #plE01 eq 0 then
        // Early exit if no places of slope in (0,1). This means that we are in the ordinary case.
        assert IsOrdinary(isog);
        dm:=OneIdeal(WR);
        dm`DeltaEndomorphismRing:=ZFVOrder(isog);
        Qm0,qm0:=Quotient(dm,dm);
        FQm0:=IdentityHomomorphism(Qm0);
        VQm0:=FQm0;
        isog`SemilinearOperatorsWType:=<Qm0,qm0,FQm0,VQm0,dm,0,dm,slopes>;
        return [dm]; 
    end if;

    // We construct the OA{F,V}-ideal J in whose quotient we will compute the approximations of the semilinear
    // operators to check the F-V-stability of the candidates.
    if not dual then
        exps_all:=ExponentsWType(isog,slopes);
    elif dual then
        exps_all:=ExponentsDual(isog);
    end if;
    exps:=exps_all[1];
    //"WARNING: changing J for test purposes";exps:=exps_all[2];
    plA:=places_with_groups(isog,slopes); // sorted by sigma !!!
    assert #plA eq #exps;
    JOA:=&*[ plA[i]^exps[i] : i in [1..#exps] ]; 
    assert JOA subset OA;
    J:=WR!!JOA;
    ZBasisLLL(J);
    vprintf Algorithm_2,2 : "vals of the F-V stable OA-ideal J chosen for the container = %o\n",
                            [Valuation(OA!!J,P) : P in plA];

    if CandidatesInQuotient then
        vprintf Algorithm_2,1 : "Computing the precision m0...";
        m0:=PrecisionForFVStabilityTest(isog,J,slopes : dual:=dual);
        vprintf Algorithm_2,1 : "done\n";
        if GetAssertions() ge 3 then
            // Expensive: we compare m0 with the precision obtained by constructing all the candidates
            // in the DieudonneAlgebra and Delta-scaling them inside J. The latter also takes into account
            // the places of slope 0 and 1 when slopes is "(0,1)", so it can be bigger.
            _,m0_scaling:=DeltaScaleInside(isog,J,WRIdealsWithFVStableExtensionToOA(isog,slopes : dual:=dual));
            assert m0 le m0_scaling;
            assert slopes eq "(0,1)" or m0 eq m0_scaling;
        end if;
    else
        candidates:=WRIdealsWithFVStableExtensionToOA(isog,slopes : dual:=dual);
        vprintf Algorithm_2,1 : "Delta-scaling the %o candidates into J...",#candidates;
        candidates,m0:=DeltaScaleInside(isog,J,candidates);
        vprintf Algorithm_2,1 : "done\n";
    end if;

    if IncreaseMinimumPrecisionForSemilinearFVBy gt 0 then
        m0_old:=m0;
        m0+:=IncreaseMinimumPrecisionForSemilinearFVBy;
        vprintf Algorithm_2:"Incresing m0 from %o to %o, using IncreaseMinimumPrecisionForSemilinearFVBy\n",m0_old,m0;
    end if;
    //m1:=m0+10; "WARNING: m0 is forced now from ",m0,"to",m1; m0:=m1; //for debugging

    vprintf Algorithm_2 : "m0 = %o\n",m0;

    vprintf Algorithm_2 : "Computing Qm0,qm0,FQm0,VQm0...";
    if not dual then
        Qm0,qm0,FQm0,VQm0,den_ideal:=SemilinearOperatorsWType(isog,J,m0,slopes);
    elif dual then
        Qm0,qm0,FQm0,VQm0,den_ideal:=SemilinearOperatorsDualComp(isog,J,m0);
    end if;
    assert IsPowerOf(#Qm0,CharacteristicFiniteField(isog));
    vprintf Algorithm_2 : "done\n";

    if CandidatesInQuotient then
        WR_F_V_idls:=FVStableWRIdealsInQuotient(isog,J,m0,slopes : dual:=dual);
    else
        is_F_V_stable:=function(I)
            assert2 I subset J;
            I_Qm0:=sub<Qm0 | [qm0(z) : z in ZBasis(I) ]>;
            IFV_Qm0:=sub<Qm0 | &cat[[z,FQm0(z),VQm0(z)] : z in Generators(I_Qm0)] >;
            vprintf Algorithm_2,3 : "[I_Q+F_Q(I_Q)+V_Q(I_Q):I_Q] = %o\n",Index(IFV_Qm0,sub<IFV_Qm0|I_Qm0>);
            return I_Qm0 eq IFV_Qm0;
        end function;

        WR_F_V_idls:=[ ];
        vprintf Algorithm_2,2 : "Started checking for F-V stability:";
        for iI in [1..#candidates] do
            vprintf Algorithm_2,3 : "\nfor the %oth ideal from candidates:",iI;
            I:=WR!!candidates[iI];
            if is_F_V_stable(I) then
                vprintf Algorithm_2,2 : "y";
                Append(~WR_F_V_idls,I);
            else
                vprintf Algorithm_2,2 : "n";
            end if;
        end for;
        vprintf Algorithm_2,2 : "\n";
    end if;

    Delta_isom_classes_WR_F_V:=[ ];
    delta_inverses_mult_rings:=[];
    for iI in [1..#WR_F_V_idls] do
        I:=WR_F_V_idls[iI];
        assert Order(I) eq WR;
        // For each WR{F,V}-ideal (or WR'{F',V'}-ideal) I we compute Delta^-1((I:I)).
        // This will be the p-part (or the (0,1)-part) of the endomorphism ring. Since
        // computing Delta^-1 of something is expensive, we store it in case more than one
        // I share the same multiplicator ring (I:I) in A.
        mI:=MultiplicatorRing(I);
        t:=exists(S){pair[2]:pair in delta_inverses_mult_rings|pair[1] eq mI};
        if not t then
            Sid:=DeltaInverseIdeal(isog,WR!!OneIdeal(mI));
            S:=Order(ZBasis(Sid));
            assert Sid eq Order(Sid)!!OneIdeal(S);
            Append(~delta_inverses_mult_rings,<mI,S>);
        end if;
        I`DeltaEndomorphismRing:=S;
        Append(~Delta_isom_classes_WR_F_V,I);
    end for;

    return Delta_isom_classes_WR_F_V;
end intrinsic;

/*
    //TESTs

    //////////////////////
    // Exponents
    //////////////////////
    // TODO this test is too long.
    PP<x>:=PolynomialRing(Integers());
    SetAssertions(2);
    AttachSpec("depends.spec");
    AttachSpec("spec");
    all:=Split(Read("~/IsomClAbVarFqCommEndAlg/tests/weil_poly_sq_not_prime-ord-almord.txt"));
    for s in all do
        cc:=[StringToInteger(c):c in Split(s,"[,]")];
        g:=(#cc-1) div 2;
        q:=Round(cc[1]^(1/g));
        test,p,a:=IsPrimePower(q);
        if a lt 4 then
            h:=PP!cc;
            isog:=IsogenyClass(h);
            conj_pairs,rho_id,rho_notid:=SortPlacesOfQFAbove_p(isog);
            printf "%o,%o,%o",#conj_pairs,#rho_id,#rho_notid;
            if not #ExponentsWType(isog,"all") eq #ExponentsDual(isog) then
                printf " ERROR\n \t%o\n\t%o",StripWhiteSpace(Sprint(ExponentsWType(isog,"all"))),
                                               StripWhiteSpace(Sprint(ExponentsDual(isog)));
            end if;
            printf "\n";
        end if;
    end for;

    //////////////////////
    // IsomorphismClassesDieudonneModulesCommEndAlg
    //////////////////////

    PP<x>:=PolynomialRing(Integers());
    SetAssertions(2);
    AttachSpec("depends.spec");
    AttachSpec("spec");
    all:=[
        <x^4+16,5/8>
        ,<x^4 - 4*x^2 + 16, 5/12>
        ,<x^6 - x^5 + 4*x^3 - 16*x + 64, 17/12>
        ,<x^6 - 3*x^5 + 8*x^4 - 16*x^3 + 32*x^2 - 48*x + 64, 5>
        ,<x^6 + x^5 - 4*x^3 + 16*x + 64, 17/12>
        ,<x^6 - 3*x^5 + 8*x^4 - 20*x^3 + 32*x^2 - 48*x + 64, 3> 
        ,<x^6 + 3*x^5 + 8*x^4 + 20*x^3 + 32*x^2 + 48*x + 64, 3>
        ,<x^4 + 4*x^2 + 16, 7/9>
    ];
    for s in all do
        h:=s[1];
        isog:=IsogenyClass(h);
        t0:=Cputime();
            N:=#IsomorphismClassesDieudonneModulesCommEndAlg(isog,"all":dual:=true);
        t1:=Cputime(t0);
        isog:=IsogenyClass(h);
        t0:=Cputime();
            M:=#IsomorphismClassesDieudonneModulesCommEndAlg(isog,"all":dual:=false);
        t2:=Cputime(t0);
        printf "t_dual_true=%o\tt_dual_false=%o\t%o\t%o\n",t1,t2,M ne N select "ERR" else "OK "
                                                    ,StripWhiteSpace(Sprint(Coefficients(h)));
    end for;

    //////////////////////
    // PrecisionForFVStabilityTest vs DeltaScaleInside
    //////////////////////
    // The precision m0 given by PrecisionForFVStabilityTest is compared with the one obtained by
    // Delta-scaling inside J all the candidates returned by WRIdealsWithFVStableExtensionToOA.
    // They must be equal when slopes is "all". When slopes is "(0,1)" the first one can be smaller,
    // since DeltaScaleInside takes into account also the places of slope 0 and 1.
    // The semilinear operators are not computed.

    PP<x>:=PolynomialRing(Integers());
    SetAssertions(2);
    AttachSpec("depends.spec");
    AttachSpec("spec");
    all:=[
        x^4+16
        ,x^4 - 4*x^2 + 16
        ,x^6 - x^5 + 4*x^3 - 16*x + 64
        ,x^6 - 3*x^5 + 8*x^4 - 16*x^3 + 32*x^2 - 48*x + 64
        ,x^6 + x^5 - 4*x^3 + 16*x + 64
        ,x^6 - 3*x^5 + 8*x^4 - 20*x^3 + 32*x^2 - 48*x + 64
        ,x^6 + 3*x^5 + 8*x^4 + 20*x^3 + 32*x^2 + 48*x + 64
        ,x^4 + 4*x^2 + 16
        ,x^6 - 4*x^5 + 21*x^4 - 54*x^3 + 189*x^2 - 324*x + 729
        ,x^6 - x^5 - 3*x^4 + 45*x^3 - 27*x^2 - 81*x + 729 // 3.9.ab_ad_bt
        ,x^8 + x^7 + x^6 + 4*x^5 - 4*x^4 + 16*x^3 + 16*x^2 + 64*x + 256 // 4.4.b_b_e_ae
        ,x^8 - 6*x^7 + 18*x^6 - 36*x^5 + 68*x^4 - 144*x^3 + 288*x^2 - 384*x + 256 // 4.4.ag_s_abk_cq
    ];
    for h in all do
        for setting in [ <"(0,1)",false>, <"all",false>, <"all",true> ] do
            slopes,dual:=Explode(setting);
            isog:=IsogenyClass(h);
            plE0,plE01,plE1:=PlacesOfQFAbove_p(isog);
            if slopes eq "(0,1)" and #plE01 eq 0 then continue; end if;
            plE:=slopes eq "(0,1)" select plE01 else plE0 cat plE01 cat plE1;
            plA:=&cat[PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu):nu in plE];
            exps:=dual select ExponentsDual(isog) else ExponentsWType(isog,slopes);
            _,_,_,_,_,_,OA,_,WR:=DieudonneAlgebraCommEndAlg(isog);
            J:=WR!!&*[ plA[i]^exps[1][i] : i in [1..#plA] ]; // as in IsomorphismClassesDieudonneModulesCommEndAlg
            t0:=Cputime();
                m0:=PrecisionForFVStabilityTest(isog,J,slopes : dual:=dual);
            t1:=Cputime(t0);
            t0:=Cputime();
                _,m0_scaling:=DeltaScaleInside(isog,J,WRIdealsWithFVStableExtensionToOA(isog,slopes : dual:=dual));
            t2:=Cputime(t0);
            ok:=m0 le m0_scaling and (slopes eq "(0,1)" or m0 eq m0_scaling);
            printf "t_formula=%o\tt_scaling=%o\tm0=%o/%o\t%o\t%o\t%o dual=%o\n",t1,t2,m0,m0_scaling,
                            ok select "OK " else "ERR",StripWhiteSpace(Sprint(Coefficients(h))),slopes,dual;
        end for;
    end for;

    //////////////////////
    // IsomorphismClassesDieudonneModulesCommEndAlg: CandidatesInQuotient true vs false
    //////////////////////
    // The two methods must return the same number of Delta-isomorphism classes, with the same
    // endomorphism rings and a-numbers (of the local-local part if slopes is "(0,1)"), but possibly
    // different representatives. The precision m0 of the first method must be at most the one of the
    // second one, with equality if slopes is "all".

    PP<x>:=PolynomialRing(Integers());
    SetAssertions(2);
    AttachSpec("depends.spec");
    AttachSpec("spec");
    all:=[
        //x^4+16 // currently fails the assertion VQm0(FQm0(g)) eq p*g in SemilinearOperatorsWType
        x^4 - 4*x^2 + 16
        ,x^6 - x^5 + 4*x^3 - 16*x + 64
        ,x^6 - 3*x^5 + 8*x^4 - 16*x^3 + 32*x^2 - 48*x + 64
        ,x^6 + x^5 - 4*x^3 + 16*x + 64
        ,x^6 - 3*x^5 + 8*x^4 - 20*x^3 + 32*x^2 - 48*x + 64
        ,x^6 + 3*x^5 + 8*x^4 + 20*x^3 + 32*x^2 + 48*x + 64
        //,x^4 + 4*x^2 + 16 // currently fails the assertion VQm0(FQm0(g)) eq p*g in SemilinearOperatorsWType
        ,x^6 - 4*x^5 + 21*x^4 - 54*x^3 + 189*x^2 - 324*x + 729
        ,x^6 - x^5 - 3*x^4 + 45*x^3 - 27*x^2 - 81*x + 729 // 3.9.ab_ad_bt
        ,x^8 + x^7 + x^6 + 4*x^5 - 4*x^4 + 16*x^3 + 16*x^2 + 64*x + 256 // 4.4.b_b_e_ae
    ];
    invariants:=function(h,slopes,dual,in_quotient)
    // returns the sorted sequence of pairs <[OE:End(M)],a-number of M> for the output M's, m0 and the time
        isog:=IsogenyClass(h);
        t0:=Cputime();
            dms:=IsomorphismClassesDieudonneModulesCommEndAlg(isog,slopes : dual:=dual,
                                                                CandidatesInQuotient:=in_quotient);
        t:=Cputime(t0);
        Q,mQ,F,V,_,m0:=Explode(dual select isog`SemilinearOperatorsDualComp else isog`SemilinearOperatorsWType);
        OE:=MaximalOrder(DeligneAlgebra(isog));
        q:=FiniteField(isog);
        inv:=[];
        for dm in dms do
            M:=sub<Q|[mQ(z):z in ZBasis(dm)]>;
            FM:=sub<M|[M!F(M.i):i in [1..Ngens(M)]]>;
            VM:=sub<M|[M!V(M.i):i in [1..Ngens(M)]]>;
            Append(~inv,<Index(OE,dm`DeltaEndomorphismRing),Ilog(q,Index(M,FM+VM))>);
        end for;
        return Sort(inv),m0,t;
    end function;
    for h in all do
        for setting in [ <"(0,1)",false>, <"all",false>, <"all",true> ] do
            slopes,dual:=Explode(setting);
            if slopes eq "(0,1)" and IsOrdinary(IsogenyClass(h)) then continue; end if;
            inv1,m01,t1:=invariants(h,slopes,dual,true);
            inv2,m02,t2:=invariants(h,slopes,dual,false);
            ok:=inv1 eq inv2 and m01 le m02 and (slopes eq "(0,1)" or m01 eq m02);
            printf "t_quotient=%o\tt_algebra=%o\tm0=%o/%o\t#classes=%o/%o\t%o\t%o\t%o dual=%o\n",t1,t2,m01,m02,
                            #inv1,#inv2,ok select "OK " else "ERR",StripWhiteSpace(Sprint(Coefficients(h))),slopes,dual;
        end for;
    end for;
*/

/* TESTS

    printf "### Testing IsomorphismClassesDieudonneModulesCommEndAlg:";
    //AttachSpec("depends.spec"); AttachSpec("spec");
    SetAssertions(2);
    PP<x>:=PolynomialRing(Integers());
    // The expected numbers are regression values: they were computed with this package on 2026-12-14
    // (commit a5a546c). There is no independent count of them.
    // The two methods "(0,1)" and "all" are also compared with each other: they give the same number when
    // the isogeny class has no part of slope 0 or 1, as for the first three classes (supersingular). The
    // last one is 3.4.a_ad_c, which has parts of slope 0 and 1 (and a singular prime of slope 0).
    // The first three classes are among those of the bug fixed in 4d69d77 (asserts at assertion level 2 in
    // SemilinearOperatorsWType).
    data:=[ <x^4+16,3,3>, <x^4+4*x^2+16,14,14>, <x^4+2*x^3+8*x^2+8*x+16,4,4>, <x^6-3*x^4+2*x^3-12*x^2+64,2,18> ];
    for d in data do
        h,n01,nall:=Explode(d);
        for slopes in ["(0,1)","all"] do
            // a new isogeny class for each method: the semilinear operators are stored in it
            isog:=IsogenyClass(h);
            dm:=IsomorphismClassesDieudonneModulesCommEndAlg(isog,slopes);
            assert #dm eq (slopes eq "(0,1)" select n01 else nall);
            printf ".";
        end for;
    end for;
    SetAssertions(1);
    printf " all good!";
*/
