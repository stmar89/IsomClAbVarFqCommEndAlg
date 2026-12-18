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
// Copyright 2026, S. Marseglia
/////////////////////////////////////////////////////

declare verbose Pols,3;

// the first 2 are taken from AbVarFqIsogenies
declare attributes AlgEtQOrd:UnitsModTotPos,TotPosUnitsModUbarU,TransversalQuotientUnitGroups;

// taken from AbVarFqIsogenies
intrinsic UnitsModTotPos(S::AlgEtQOrd)->SeqEnum[AlgEtQElt]
{Given an order S in a CM-etale algebra K returns a set of representative in K of the quotient S^*/S_+^*, where S_+^* is the subgroup of totally real totally positive units of S.}
    if not assigned S`UnitsModTotPos then
        U,u:=UnitGroup(S);
        Up:=TotallyRealPositiveUnitGroup(S);
        S`UnitsModTotPos:=[u(v):v in Transversal(U,Up)];
    end if;
    return S`UnitsModTotPos;
end intrinsic;

// taken from AbVarFqIsogenies
intrinsic TotPosUnitsModUbarU(S::AlgEtQOrd)->SeqEnum[AlgEtQElt]
{Given an order S in a CM-etale algebra K returns a set of representative in K of the quotient S_+^*/(S^* meet <u*\bar(u): u in S^*>, where S_+^* is the subgroup of totally real totally positive units of S.}
    if not assigned S`TotPosUnitsModUbarU then
        U,u:=UnitGroup(S);
        Up:=TotallyRealPositiveUnitGroup(S);
        if IsConjugateStable(S) then
            gens:=[Up!(U.i+ComplexConjugate(u(U.i))@@u): i in [1..Ngens(U)]];
            den:=sub<Up|gens>;
        else
            UK,uK:=UnitGroup(MaximalOrder(Algebra(S)));
            gens_inUK:=[(UK!(U.i)+(ComplexConjugate(u(U.i))@@uK)): i in [1..Ngens(U)]];
            den:=Up meet sub<UK|gens_inUK>;
        end if;
        trans:=Transversal(Up,den);
        S`TotPosUnitsModUbarU:=[u(t):t in trans];
    end if;
    return S`TotPosUnitsModUbarU;
end intrinsic;

intrinsic TransversalQuotientUnitGroups(T::AlgEtQOrd,S::AlgEtQOrd)->SeqEnum[AlgEtQElt]
{Returns a transversal of T^*/(S^* meet T^*). The ouput is stored in an attribute populated on demand.}
    hS:=myHash(S);
    if not assigned T`TransversalQuotientUnitGroups then
        T`TransversalQuotientUnitGroups:=AssociativeArray();
    end if;
    if not IsDefined(T`TransversalQuotientUnitGroups,hS) then
        if T subset S then
            T`TransversalQuotientUnitGroups[hS]:=[One(Algebra(T))];
        else
            UT,uT:=UnitGroup(T);
            US,uS:=UnitGroup(S);
            V:=UT meet US;
            assert V subset UT;
            T`TransversalQuotientUnitGroups[hS]:=[uT(x):x in Transversal(UT,V)];
        end if;
    end if;
    return T`TransversalQuotientUnitGroups[hS];
end intrinsic;

// The part of the computation of the principal polarizations of AV which does not depend on the CM-type PHI:
// the self-dualities x0 with x0*I = Iv that also identify M with Mv at p, and, for each of them, the elements
// lambda = x0*t, with t running over UnitsModTotPos(S), which are totally imaginary (lambda = -bar(lambda)).
// It is stored in AV`PrincPolsCandidates, as a sequence with one entry per x0: the sequence of the totally
// imaginary lambda's, in the order of UnitsModTotPos(S). The intrinsic below only has to test PHI-positivity on
// these elements, so calling it for all the CM-types costs about one call (before, the isomorphism test
// IsIsomorphic(Iv,I) and the test at p were repeated for every CM-type).
// The cache is valid in the session only: the duals, and hence the x0's, depend on the element delta, which is
// fixed for the whole session (see SemilinearOperators.m).
declare attributes AbelianVarietyFq : PrincPolsCandidates;

principal_polarizations_candidates:=function(AV)
    if assigned AV`PrincPolsCandidates then
        return AV`PrincPolsCandidates;
    end if;
    p:=CharacteristicFiniteField(AV);
    I,M:=GeneralizedDeligneModule(AV);
    Iv,Mv:=DualAbelianVarietyCommEndAlg(AV);
    S:=EndomorphismRing(AV);
    cands:=[];
    if not IsConjugateStable(S) then
        vprintf Pols,1: "End is not conjugate stable.\n";
        AV`PrincPolsCandidates:=cands;
        return cands;
    end if;
    test,x0:=IsIsomorphic(Iv,I);
    if not test then
        vprintf Pols,1: "Selfduality fails at the non-local-local part.\n";
        AV`PrincPolsCandidates:=cands;
        return cands;
    end if;
    assert x0*I eq Iv;
    T:=MultiplicatorRing(I);
    T_S:=TransversalQuotientUnitGroups(T,S);
    x0s:=[];
    _,_,_,_,_,_,_,Delta_map:=DieudonneAlgebraCommEndAlg(IsogenyClass(AV));
    for v in T_S do
        x1:=x0*v;
        N:=Delta_map(x1)*M;
        B:=N meet Mv;
        test:=((Index(N,B) mod p ne 0) and (Index(Mv,B) mod p ne 0));
        // test is true iff (N+Mv)_p=(N cap Mv)_p iff N_p eq Mv_p
        if test then
            Append(~x0s,x1);
        end if;
    end for;
    if #x0s eq 0 then
        vprintf Pols,1: "Selfduality fails at the local-local part.\n";
        AV`PrincPolsCandidates:=cands;
        return cands;
    end if;
    vprintf Pols,1: "We have %o selfduality.\n",#x0s;
    trans:=UnitsModTotPos(S);
    for x0 in x0s do
        // the totally imaginary elements x0*t, in the order of trans
        Append(~cands,[ x0*t : t in trans | x0*t eq -ComplexConjugate(x0*t) ]);
    end for;
    vprintf Pols,1 : "is there a symmetric selfduality?\t%o\n",exists{ c : c in cands | #c gt 0 };
    AV`PrincPolsCandidates:=cands;
    return cands;
end function;

intrinsic PrincipalPolarizationsUpToIsomorphism(AV::AbelianVarietyFq,PHI::AlgEtQCMType)->SeqEnum[AlgEtQElts]
{Given an abelian variety AV over a finite field Fq with commutative endomorphism algebra E and a CM-type PHI of E, it returns a sequence of totally imaginary elements of E representing the isomorphism classes of PHI-principal polarizations of AV, that is, we required them to be PHI-positive. The output is the set of the principal polarizations of AV only when PHI is admissible for the element delta used by the package for the duality: use the version with AV only, which takes care of this, unless the CM-type is prescribed. The part of the computation which does not depend on PHI is stored in AV, so calling this intrinsic for many CM-types costs little more than one call.}
    // The arguments of vprintf are evaluated also when the verbose level is 0: the tests whose values are only
    // printed are made only when they are printed.
    if GetVerbose("Pols") ge 1 then
        vprintf Pols,1: "is the CM-type admissible?\t\t%o\n",IsAdmissibleCMType(IsogenyClass(AV),PHI);
    end if;
    S:=EndomorphismRing(AV);
    output:=[Algebra(S)|]; //empty list
    cands:=principal_polarizations_candidates(AV);
    homs:=Homs(PHI);
    is_PHI_positive:=func< lambda | forall{phi:phi in homs| Im(phi(lambda)) gt 0} >;
    if GetVerbose("Pols") ge 1 then
        vprintf Pols,1 : "is there a PHI-positive symmetric selfduality?\t%o\n",
                         exists{ c : c in cands | exists{ lambda : lambda in c | is_PHI_positive(lambda) } };
    end if;
    // For each x0, the first PHI-positive totally imaginary lambda=x0*t (as before the cache: the same element is
    // chosen), times the representatives of S_+^*/<u*bar(u)>.
    for c in cands do
        for lambda in c do
            if is_PHI_positive(lambda) then
                output cat:=[lambda*u : u in TotPosUnitsModUbarU(S)];
                break lambda;
            end if;
        end for;
    end for;
    return output;
end intrinsic;

intrinsic PrincipalPolarizationsUpToIsomorphism(AV::AbelianVarietyFq)->SeqEnum[AlgEtQElts]
{Given an abelian variety AV over a finite field Fq with commutative endomorphism algebra E, it returns a sequence of totally imaginary elements of E representing the isomorphism classes of principal polarizations of AV. The CM-type used for the positivity is the one returned by AdmissibleCMType: it is admissible for the element delta used by the package for the duality, which is what makes the output the set of the principal polarizations. Any other admissible CM-type gives the same number of them.}
    PHI:=AdmissibleCMType(IsogenyClass(AV));
    return PrincipalPolarizationsUpToIsomorphism(AV,PHI);
end intrinsic;

// More TESTs in /tests/test_Pols.m

/* TESTS

    printf "### Testing PrincipalPolarizationsUpToIsomorphism:";
    //AttachSpec("depends.spec"); AttachSpec("spec");
    SetAssertions(2);
    PP<x>:=PolynomialRing(Integers());
    // The version of PrincipalPolarizationsUpToIsomorphism before the PHI-independent part was cached in
    // AV`PrincPolsCandidates (2026-12-18): for every CM-type and every isomorphism class the cached version must
    // return the same elements, in the same order.
    pols_no_cache:=function(AV,PHI)
        p:=CharacteristicFiniteField(AV);
        I,M:=GeneralizedDeligneModule(AV);
        Iv,Mv:=DualAbelianVarietyCommEndAlg(AV);
        S:=EndomorphismRing(AV);
        output:=[Algebra(S)|];
        if not IsConjugateStable(S) then return output; end if;
        test,x0:=IsIsomorphic(Iv,I);
        if not test then return output; end if;
        T:=MultiplicatorRing(I);
        x0s:=[];
        _,_,_,_,_,_,_,Delta_map:=DieudonneAlgebraCommEndAlg(IsogenyClass(AV));
        for v in TransversalQuotientUnitGroups(T,S) do
            x1:=x0*v;
            N:=Delta_map(x1)*M;
            B:=N meet Mv;
            if (Index(N,B) mod p ne 0) and (Index(Mv,B) mod p ne 0) then Append(~x0s,x1); end if;
        end for;
        homs:=Homs(PHI);
        for x0 in x0s do
            for t in UnitsModTotPos(S) do
                lambda:=x0*t;
                if lambda eq -ComplexConjugate(lambda) and forall{phi:phi in homs| Im(phi(lambda)) gt 0} then
                    output cat:=[lambda*u : u in TotPosUnitsModUbarU(S)];
                    break t;
                end if;
            end for;
        end for;
        return output;
    end function;
    for h in [ x^4+2*x^3+8*x^2+8*x+16, x^4-x^3+2*x^2-2*x+4 ] do
        isog:=IsogenyClass(h);
        iso:=IsomorphismClassesCommEndAlg(isog:dual:=true);
        PHIs:=AllCMTypes(isog);
        for PHI in PHIs, A in iso do
            assert PrincipalPolarizationsUpToIsomorphism(A,PHI) eq pols_no_cache(A,PHI);
        end for;
        // the mass sum #PP(A)/#Aut is the same for all admissible CM-types (the number of principal polarizations
        // of a single A can depend on the admissible CM-type)
        adm:=AllAdmissibleCMTypes(isog);
        auts:=[ #TorsionSubgroup(UnitGroup(EndomorphismRing(A))) : A in iso ];
        assert #{ &+[ #PrincipalPolarizationsUpToIsomorphism(iso[i],PHI)/auts[i] : i in [1..#iso] ] : PHI in adm } eq 1;
        printf ".";
    end for;
    printf " all good!\n";

*/
