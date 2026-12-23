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
// Copyright 2026, S. Marseglia
/////////////////////////////////////////////////////

/////////////////////////////////////////////////////
// Admissible pairs (delta,PHI): the local signs
/////////////////////////////////////////////////////
// Let E be the commutative endomorphism algebra of the isogeny class, A=L\otimes E the Dieudonne algebra,
// alpha the coefficient of F=alpha*sigma and delta the element used for the duality (M^dual=delta^-1*bar(M)^t).
// A pair (delta,PHI) is admissible when the duality given by delta and the positivity test given by the
// CM-type PHI come from the same polarization. Admissibility is decided, modulo a global group X, by finitely
// many local signs c_v(delta) in {1,-1}, one for each place v of E^+ above p which is not split in E, and,
// when PHI does not satisfy the Shimura-Taniyama condition, by a parity at the split places (see THE VERDICT).
// This file computes the sign at an inert place, and at a ramified place by Prop. 4.9 of the delta-note
// when p is odd, with no condition on the ramification index. At p=2 the sign at a ramified place is
// computed by the general recipe of Section 4.4 of the delta-note, in LocalSigns.m, which can also be asked
// for at odd p with the parameter UseGeneralRecipe of LocalSignAtRamifiedPlace and IsAdmissibleCMType.
// The places of slope different from 1/2 lie above split places, where every symbol is trivial, so no sign
// is needed on the etale and multiplicative parts.
//
// THE VERDICT. By Theorem 4.2 and Propositions 3.14 and 3.15 of the delta-note, the pair (delta,PHI) is
// admissible if and only if a vector ob(delta,PHI) of F_2^t, with one coordinate for each component E_i of E,
// lies in the obstruction group X of ObstructionGroup.m. In particular, if X is everything, then every pair
// is admissible and no sign has to be computed. The vectors are written additively, (-1)^b <-> b.
// 1) If PHI satisfies the Shimura-Taniyama condition, the i-th coordinate of ob(delta,PHI) is the product
//    of the local signs over the non-split places of E_i.
// 2) Otherwise, let PHI' be a CM-type satisfying the condition obtained from PHI by exchanging some conjugate
//    pairs of embeddings, all of them inducing split places. The local signs of PHI and PHI' are the same,
//    because they depend only on the embeddings inducing non-split places, and Theorem 4.2 gives
//         ob(delta,PHI) = ob(delta,PHI') + chi(1,PHI/PHI'),
//    where the i-th coordinate of chi(1,PHI/PHI') is the number k_i of exchanged pairs of embeddings of E_i,
//    modulo 2: the factor of chi at a real place of E^+ is -1 exactly when the two CM-types differ on the
//    pair of embeddings above it. At a split place nu each conjugate pair has one embedding inducing nu and
//    one inducing bar(nu), so k_i is the sum of |PHI cap Sigma_nu|-s(nu)*n_nu modulo 2 over the split
//    places of E_i, one nu for each pair {nu,bar(nu)} (the other one gives the opposite number). So for such
//    a PHI the product of the local signs is not enough: for x^6+343 over F_7 it accepts all the 8
//    CM-types, while 4 of them are admissible (Corollary 4.8). This is what IsAdmissibleCMType tests.
// Proposition 4.7 says that exchanging one embedding of a Shimura-Taniyama PHI inducing a non-split place nu
// with its conjugate changes the sign at nu and leaves the signs at the other places unchanged: this gives
// an admissible CM-type, which satisfies the Shimura-Taniyama condition, without any search, in
// AdmissibleCMType. Once one admissible pair (delta,PHI0) is known no other sign is needed, since Theorem 4.2
// gives ob(delta,PHI)=ob(delta,PHI0)+chi(1,PHI/PHI0) for every CM-type PHI, with ob(delta,PHI0) in X: the
// pair (delta,PHI) is admissible if and only if the vector of the numbers of conjugate pairs of each
// component on which PHI and PHI0 differ, at split and non-split places alike, lies in X. This is
// AllAdmissibleCMTypes, whose output has 2^(g-t)*#X elements (Corollary 4.8); it does not use the formula
// in 2), so comparing the two is a real check.
//
// THE FORMULA AT AN INERT PLACE. With the numbering of the components of A_nu and of the slots of nu fixed
// as below,
//      c_v(delta) = (-1)^(d_j + sum_(i=j)^(j+f_v-1) (|PHI|_i - a_i)),
// where f_v=f_nu/2 is the inertia degree of v, a_i and d_i are the valuations of alpha and of delta in the
// component i, and |PHI|_i is the number of embeddings of PHI inducing nu which lie in the slot i.
//
// THE NUMBERING. We use the arithmetic Frobenius tau, as everywhere in the package, while the formula above
// is stated for sigma=tau^-1. Two changes are needed.
// 1) The formula is applied to alpha_g=p/tau^-1(bar(alpha)) instead of alpha, and to the CM-type PHI itself.
//    The conjugate-linear map x:->bar(x) turns our model into the one of the delta-note with coefficient
//    alpha_g, which satisfies alpha_g*sigma(alpha_g)*...*sigma^(a-1)(alpha_g)=pi, with the same delta, and
//    with PHI replaced by its conjugate bar(PHI) (Remark 4.3 of the delta-note, read backwards). So (delta,PHI)
//    is right for us if and only if (delta,bar(PHI)) is admissible for alpha_g, that is, by Prop. 3.6(c),
//    if and only if (delta,PHI) is admissible for alpha_g. The formulas hold only for CM-types satisfying the
//    Shimura-Taniyama condition for pi, |PHI cap Sigma_nu|=s(nu)*n_nu, and bar(PHI) satisfies it only when
//    every slope is 1/2: so they are applied to PHI, not to bar(PHI). (Applying them to bar(PHI) gives the
//    signs of a CM-type differing from PHI on every conjugate pair of the non-split places: by Prop. 4.7 the
//    vector of the obstructions is then off by the vector whose i-th coordinate is the sum of the degrees
//    [E_v^+:Qp] over the non-split places v of E_i^+, which is congruent modulo X to the same sum over the
//    split places, and which need not lie in X.)
// 2) The components are numbered in the opposite order. In the formula the numbering i satisfies
//    sigma(x)_i=x_(i+1), that is tau(x)_i=tau(x_(i-1)); the places of A returned by
//    PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF are PPs[k]=tau^(g_nu-k)(PP0), so with the 0-based
//    labelling PP[c]:=PPs[c+1] one has tau(x)_c=tau(x_(c+1)): the same shift, for tau instead of tau^-1.
//    Hence i=c0-c for a constant c0.
// Writing valbar(c) and d(c) for the valuations of bar(alpha) and of delta at PP[c], this gives
//      a_i = e_nu - valbar(c0-i-1),    d_i = d(c0-i),
// and, substituting k=c0-i and writing SlotCounts for |PHI| in the numbering of pAdicEmbeddingsData,
//      exponent(K) = d(K) + sum_(k=K-f_v+1)^(K) ( SlotCounts(u-k) + valbar(k-1) ) - f_v*e_nu
// with K=c0-j and with a single constant u=c0, which absorbs both reference choices: the place PP0 and the
// embedding which pAdicEmbeddingsData calls the slot 0 (THE CONSTANT u, below).
//
// THE CONSTANT u. The numbering of the delta-note refers to L as a subfield of an algebraic closure of Qp, while
// here L is an abstract number field: an embedding lambda of L has to be chosen, and then the component i of A at
// nu is the one of the map ev_i=sigma^i(lambda)(x)phi_nu, where phi_nu is an embedding inducing nu in the slot 0
// (HOW EACH PIECE IS COMPUTED 2), below). So c0 is the index c such that PP[c] is the kernel of ev_0: the place of
// A containing the integral elements x with ev_0(x) of positive valuation. Every embedding of the slot 0 gives the
// same kernels, since the embeddings of a slot agree on the maximal unramified subfield of E_nu. Changing lambda by
// tau^t renumbers the components by t, that is, replaces (alpha,delta) by (sigma^t(alpha),sigma^t(delta)), and since
//      sum_(i=j)^(j+f_v-1) |PHI|_i  changes by e_nu-2*|PHI|_j = e_nu  modulo 2  when j increases by 1,
// a change of u by t changes the exponent by t*e_nu modulo 2.
// - If e_nu is even the sign does not depend on u, and u=0 is used, with no p-adic computation. This is always
//   the case when a is odd, because val_nu(pi)=a*e_nu/2 is an integer at a place fixed by the CM-involution.
// - If e_nu is odd (so a is even, and so is g_nu=GCD(a,f_nu)) the sign changes with u, and u=c0 is computed by
//   inert_offsets. Lemma 6 of the omega_0 note shows that changing lambda by tau^t at all the non-split places at
//   once does not change the verdict, but this needs ONE lambda for all of them, the ramified places included.
//   So c0 is computed with the lambda of the signs at the ramified places, by the same recipe (Prop. 4.9 or the
//   general recipe of LocalSigns.m, which choose their lambda separately), at every inert place at once, and it
//   is stored with the data of that recipe. A choice made at each place separately can change the verdict: before
//   2026-12-23 the package took u=0, so c0 came from the arbitrary order of the places of A, and for
//   x^8+3*x^7+x^6-12*x^5-36*x^4-48*x^3+16*x^2+192*x+256 over F_4 (X=0, two inert places with e_nu=1) it gave the 8
//   CM-types which are not admissible (see the tests). With ramified places too, the verdict then depended on
//   lambda, that is, on which root of the defining polynomial of L Magma returns first, which can change from one
//   session to another.
//
// THE FORMULA AT A RAMIFIED PLACE (delta-note Prop. 4.9, for p odd and any e_nu, wild ramification
// p | e_nu included; Cor. 4.10 is the case e_nu=2). Let nu be fixed by the CM-involution and ramified
// over the place v of E^+ below it, let q_nu=p^f_nu, and fix roots Pi_m of -p with Pi_m^m=-p and
// Pi_(k*m)^k=Pi_m, and a lift s of the Frobenius of Qp^ur fixing them; write sqrt(-p)=Pi_2. Then, up to
// a common factor (r,E/E^+)_v with one r in Zp^*,
//      c_v(delta) = (-1)^(f_nu*e_nu/2) * red(delta_1)^((q_nu-1)/2) * red(A_nu/Pi^f_nu)^q_nu
//                                      * prod_(psi in PHI cap Sigma_nu) rho_psi^(-q_nu),
// where red(x) is the residue of a unit x and
//      A_nu     = ( alpha*sigma(alpha)*...*sigma^(f_nu-1)(alpha) )_0,
//      delta_1  = (delta)_0 / (varpi_nu*bar(varpi_nu))^(d_0/2),     d_0 = val_nu( (delta)_0 ),
//      rho_psi  = red( phi_nu(varpi_nu) / s^j(psi(varpi_nu)) )      for psi in the slot j of nu.
// The residue rho_psi does not depend on the uniformizer varpi_nu, and it is a root of unity whose order
// divides the prime-to-p part of e_nu; for e_nu=2 it is a sign, which is what gives Cor. 4.10.
// Here ( )_0 is the component 0 of A at nu, varpi_nu is a uniformizer of E_nu, phi_nu is an embedding
// inducing nu which lies in the slot 0, and s is a lift of the Frobenius of Qp^ur fixing Pi.
//
// HOW EACH PIECE IS COMPUTED. The same bridge as above is used: the formula is applied to
// alpha_g=p/tau^-1(bar(alpha)) and to the CM-type PHI itself (THE NUMBERING 1)).
// 1) The ambient field. We start from the ring of the p-adic roots fixed by pAdicEmbeddingsData, so that
//    places and slots are the ones of the package, adjoin the unramified extension containing the roots of
//    the defining polynomial of L, and adjoin one root Pi_M of -p, where M is the least common multiple of
//    the e_nu of the ramified places (none if there is no ramified place: then only the constants u of the
//    inert places are computed). All the roots the formula needs are then powers of it, Pi_m=Pi_M^(M/m),
//    so the compatibility Pi_(k*m)^k=Pi_m holds by construction; every e_nu is even, hence so is M, and
//    sqrt(-p)=Pi_M^(M/2). The root Pi_M is chosen ONCE for the whole isogeny class: another choice changes
//    it by a root of unity and multiplies the signs by the symbols of one rational scalar, which is exactly
//    the common factor (r,E/E^+)_v that Prop. 4.9 leaves undetermined (for e_nu=2, replacing Pi_2 by -Pi_2
//    multiplies c_v by (-1)^f_nu at every ramified place at once). This is why all the ramified places are
//    computed together and cached in one attribute.
// 2) The components of A. Writing x in A as a polynomial in pi_A with coefficients in L (the isomorphism
//    mAW of DieudonneAlgebraCommEndAlg), the component i of x at nu is
//         ev_i(x) = sum_k lambda_i(c_k)*r^k,     r = phi_nu(F),  lambda_i = sigma^i(lambda),
//    because the identification of the delta-note is theta\otimes beta:->(sigma^i(theta)phi_nu(beta))_i.
//    Hence ev_i(sigma(x))=ev_(i+1)(x) and
//         A_nu = prod_(j<f_nu) ev_j(alpha_g),    ev_j(alpha_g) = p/ev_(j+1)(bar(alpha)),
//    so no implementation of sigma on A is needed. The embedding lambda of L may be chosen freely:
//    replacing it by tau^t*lambda replaces (alpha,delta) by (sigma^t(alpha),sigma^t(delta)), and
//    M:->sigma^t(M) carries admissible pairs to admissible pairs (Lemma 6 of the omega_0 note), so the
//    verdict does not change, provided the same lambda numbers the components at the inert places with e_nu
//    odd (THE CONSTANT u, above). So may the anchor phi_nu among the e_nu embeddings of the slot 0: Prop. 4.9
//    holds for every phi_nu in Sigma_nu, the common factor r does not depend on it, and the slots do not
//    change. For instance, the conjugate of phi_nu lies in the slot 0 too, and replacing phi_nu by it
//    multiplies every rho_psi by red(bar(varpi_nu)/varpi_nu)=-1; so the product of the rho_psi^(-q_nu)
//    changes by (-1)^(e_nu*f_nu/2), and red(A_nu/Pi^f_nu)^q_nu by the same sign (for e_nu=2 both are
//    (-1)^f_nu).
// 3) The residues. s acts on the residues as x:->x^(1/p), so red(s^j(y))=red(y)^(p^-j) for a unit y. The
//    value psi(varpi_nu) is not a unit, so it is split as psi(varpi_nu)=Pi_(e_nu)*x_psi with x_psi a unit:
//    both factors have valuation 1/e_nu. Since s fixes Pi_(e_nu) (in the wild case only up to an element of
//    residue 1, which is all that is used), s^j(psi(varpi_nu))=Pi_(e_nu)*s^j(x_psi) and
//         rho_psi = red(x_(phi_nu))*red(x_psi)^(-p^-j),
//    so no lift s has to be constructed. Each rho_psi is a root of unity of order dividing the prime-to-p
//    part of e_nu, and the whole product is a sign, which is asserted: a strong check on the computation.

import "LocalSigns.m" : general_ramified_signs;

declare verbose AdmissibleCMType,2;

// The data of the signs at the ramified places by Prop. 4.9: <kk,base,rho,off>, see ramified_sign_data below,
// where off holds the constants u of the inert places with e_nu odd, computed with the same lambda (THE CONSTANT
// u, at the top of the file). It is stored for the whole isogeny class because the square root of -p must be the
// same at every ramified place, and lambda the same at every non-split place.
declare attributes IsogenyClassFq : RamifiedSignData;

// The data of the signs at the ramified places by the general recipe of LocalSigns.m: <ram,ks0,signs0,off>, where
// ram are the indices in pAdicEmbeddingsData of the ramified places, ks0 the indices in HomsToC of the
// embeddings of the CM-type PHI0 for which the recipe is computed, signs0[j] the sign of PHI0 at ram[j], and off
// the constants u of the inert places with e_nu odd, computed with the lambda of the recipe (empty if there is no
// ramified place). It is stored for the whole isogeny class because one omega_0 must serve every ramified place,
// and one lambda every non-split place.
declare attributes IsogenyClassFq : RamifiedSignDataGeneral;

// The involution induced by the complex conjugation on the indices of HomsToC, and the output of
// AdmissibleCMType, both populated on demand.
declare attributes IsogenyClassFq : ConjugateHomsToC,
                                    AdmissibleCMType;

/////////////////////////////////////////////////////
// Local functions
/////////////////////////////////////////////////////

is_inert:=function(isog,nu)
// Returns whether the place nu of the DeligneAlgebra is inert over E^+, that is, whether it is fixed by the
// CM-involution and the involution is not the identity on the residue field: the fixed places which are
// trivial on the residue field are the ramified ones.
    if not IsConjugateStable(nu) then
        return false;
    end if;
    OE:=MaximalOrder(DeligneAlgebra(isog));
    return exists{ z : z in ZBasis(OE) | not ComplexConjugate(z)-z in nu };
end function;

conjugate_homs:=function(isog)
// Returns the sequence bar such that HomsToC(E)[bar[k]] is the complex conjugate of HomsToC(E)[k]. The
// embeddings are compared through their values at the Frobenius, as in IndexOfHomToC.
    if not assigned isog`ConjugateHomsToC then
        E:=Algebra(ZFVOrder(isog));
        F:=PrimitiveElement(E);
        homs:=HomsToC(E);
        eps:=10^(-Precision(Codomain(homs[1])) div 2);
        bar:=[ rep{ k2 : k2 in [1..#homs] | Abs(ComplexConjugate(homs[k](F))-homs[k2](F)) lt eps } :
               k in [1..#homs] ];
        assert forall{ k : k in [1..#homs] | bar[bar[k]] eq k and bar[k] ne k }; // h is squarefree, so E is CM
        isog`ConjugateHomsToC:=bar;
    end if;
    return isog`ConjugateHomsToC;
end function;

non_split_places:=function(isog)
// Returns the places of E above p which are not split over E^+, that is, those fixed by the CM-involution:
// they are the only ones carrying a local sign.
    return [ nu : nu in pAdicEmbeddingsData(isog) | IsConjugateStable(nu) ];
end function;

local_signs:=function(isog,PHI,gen)
// Returns the sequence of the local signs of the pair (delta,PHI) at the places of non_split_places. If gen is
// true, the signs at the ramified places are computed by the general recipe also when p is odd, and so are the
// constants u of the inert places with e_nu odd, which need the same lambda (THE CONSTANT u, top of the file).
    signs:=[];
    for nu in non_split_places(isog) do
        if is_inert(isog,nu) then
            Append(~signs,LocalSignAtInertPlace(isog,PHI,nu : UseGeneralRecipe:=gen));
        else
            Append(~signs,LocalSignAtRamifiedPlace(isog,PHI,nu : UseGeneralRecipe:=gen));
        end if;
    end for;
    return signs;
end function;

obstruction_vector:=function(isog,signs)
// Given the local signs of a pair (delta,PHI), as returned by local_signs, returns the obstruction
// ob(delta,PHI) of the delta-note (3.3) as a vector of F_2^t, written additively: its i-th coordinate is
// the product of the signs at the non-split places lying in the i-th component of E.
    ids:=OrthogonalIdempotents(Algebra(ZFVOrder(isog)));
    t:=#ids;
    nus:=non_split_places(isog);
    assert #signs eq #nus;
    v:=[ 0 : i in [1..t] ];
    for j in [1..#nus] do
        if signs[j] eq -1 then
            // the component of the place nus[j] is the only one whose idempotent is not in it
            v[rep{ i : i in [1..t] | not ids[i] in nus[j] }] +:= 1;
        end if;
    end for;
    return VectorSpace(GF(2),t)!v;
end function;

components_of_places:=function(isog)
// Returns the sequence comp such that comp[j] is the index of the component of E containing the j-th place of
// pAdicEmbeddingsData, in the numbering of OrthogonalIdempotents, which is the one of the coordinates of X,
// and the number t of components. As in obstruction_vector, the component of a place is the only one whose
// idempotent is not in it.
    ids:=OrthogonalIdempotents(Algebra(ZFVOrder(isog)));
    t:=#ids;
    return [ rep{ i : i in [1..t] | not ids[i] in nu } : nu in pAdicEmbeddingsData(isog) ],t;
end function;

split_parity_vector:=function(isog,PHI)
// Returns the vector chi(1,PHI/PHI') of F_2^t of THE VERDICT 2), at the top of the file, where PHI' satisfies
// the Shimura-Taniyama condition and is obtained from PHI by exchanging conjugate pairs of embeddings inducing
// split places only: its i-th coordinate is the number of exchanged pairs of the i-th component of E, modulo
// 2, which does not depend on the choice of PHI'. It is 0 if PHI satisfies the condition.
    bar:=conjugate_homs(isog);
    nus,place:=pAdicEmbeddingsData(isog);
    comp,t:=components_of_places(isog);
    ks:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI) ];
    v:=[ 0 : i in [1..t] ];
    for j in [1..#nus] do
        if IsConjugateStable(nus[j]) then
            continue j; // a non-split place: it is accounted for by its local sign
        end if;
        homs_j:=[ k : k in [1..#place] | place[k] eq j ]; // Sigma_nu, the embeddings inducing nu=nus[j]
        // bar(nu) is the place induced by the conjugate of any embedding inducing nu
        jbar:=place[bar[homs_j[1]]];
        assert jbar ne j;
        if j gt jbar then
            continue j; // one place for each pair {nu,bar(nu)}
        end if;
        // s(nu)*n_nu, the number of embeddings inducing nu in a CM-type satisfying the condition
        need:=Slope(nus[j])*#homs_j;
        assert IsCoercible(Integers(),need);
        // Each conjugate pair of embeddings of Sigma_nu cup Sigma_bar(nu) has one embedding in Sigma_nu.
        // Whatever PHI' is, the pairs on which PHI and PHI' differ are those of the symmetric difference of
        // PHI cap Sigma_nu and PHI' cap Sigma_nu, whose size is congruent to |PHI cap Sigma_nu|-s(nu)*n_nu
        // modulo 2.
        v[comp[j]]+:=#[ k : k in ks | place[k] eq j ]-Integers()!need;
    end for;
    return VectorSpace(GF(2),t)![ x mod 2 : x in v ];
end function;

type_change_vector:=function(isog,PHI,PHI0)
// Given two CM-types PHI and PHI0, returns the vector chi(1,PHI/PHI0) of F_2^t of the delta-note (Theorem
// 4.2): its i-th coordinate is the number of conjugate pairs of embeddings of the i-th component of E on
// which PHI and PHI0 differ, modulo 2, counting the pairs inducing split places as well as the others.
    _,place:=pAdicEmbeddingsData(isog);
    comp,t:=components_of_places(isog);
    ks0:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI0) ];
    v:=[ 0 : i in [1..t] ];
    for hh in Homs(PHI) do
        k:=IndexOfHomToC(isog,hh);
        if not k in ks0 then
            // PHI contains the embedding k and PHI0 its conjugate: the two CM-types differ on this pair
            v[comp[place[k]]]+:=1;
        end if;
    end for;
    return VectorSpace(GF(2),t)![ x mod 2 : x in v ];
end function;

shimura_taniyama_type:=function(isog)
// Returns a CM-type satisfying the Shimura-Taniyama condition, built one conjugate pair of embeddings at a
// time: at a place nu fixed by the CM-involution the two embeddings of a pair induce nu, so the condition
// holds for any choice, while at the other places the pairs are distributed between nu and its conjugate
// so as to give the number s(nu)*n_nu prescribed by the slope.
    E:=Algebra(ZFVOrder(isog));
    homs:=HomsToC(E);
    n:=#homs;
    bar:=conjugate_homs(isog);
    nus,place:=pAdicEmbeddingsData(isog);
    need:=[ Integers() | ];
    for i in [1..#nus] do
        s:=Slope(nus[i])*#[ k : k in [1..n] | place[k] eq i ];
        assert IsCoercible(Integers(),s);
        Append(~need,Integers()!s);
    end for;
    cnt:=[ 0 : i in [1..#nus] ];
    ks:=[];
    for k in [1..n] do
        if k gt bar[k] then
            continue k; // one embedding per conjugate pair
        end if;
        i:=place[k];
        if i eq place[bar[k]] or cnt[i] lt need[i] then
            Append(~ks,k);
            cnt[i]+:=1;
        else
            Append(~ks,bar[k]);
            cnt[place[bar[k]]]+:=1;
        end if;
    end for;
    assert cnt eq need;
    PHI:=CMType([ homs[k] : k in ks ]);
    assert IsShimuraTaniyama(isog,PHI);
    return PHI;
end function;

alpha_delta_at_place:=function(isog,nu,m)
// Given a conjugate stable place nu of the DeligneAlgebra and a precision m, returns the element alpha of the
// DieudonneAlgebra used at nu and the element delta^-1, both correct modulo the m-th power of the product of
// the places of A above nu. The CM-involution acts on these places either trivially or as a permutation of
// order 2, and the two cases use different recipes; in the second one delta_nu=1.
    PPs:=PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu);
    if BarOnIdeal(isog,PPs[1]) eq PPs[1] then
        alpha,delta_inv:=AlphaDualAtConjStablePlaceRhoId(isog,nu,m);
    else
        alpha:=AlphaDualAtConjStablePlaceRhoNotId(isog,nu,m);
        _,_,_,_,A:=DieudonneAlgebraCommEndAlg(isog);
        delta_inv:=One(A);
    end if;
    return alpha,delta_inv;
end function;

inert_offsets:=function(isog,Om,lam,Fvals)
// The constant u=c0 of the formula at every inert place nu with e_nu odd (THE CONSTANT u, at the top of the file).
// Om is a p-adic field containing the values Fvals of the Frobenius at the p-adic embeddings (as returned by
// pAdicEmbeddingValues) and the roots lam of the defining polynomial of L, ordered so that lam[i+1]=sigma^i(lam[1]);
// lam[1] is the embedding lambda. It must be the lambda used for the signs at the ramified places. Returns
//      ok  : false if the precision does not decide a valuation; off is then meaningless,
//      off : off[j] is c0 if nus[j] is an inert place with e_nu odd, and -1 otherwise, where nus are the places of
//            pAdicEmbeddingsData and c0 is the index c such that PP[c]=PPs[c+1] is the kernel of
//            ev_0=lambda(x)phi_nu, with PPs as in LocalSignAtInertPlace and phi_nu an embedding of the slot 0.
    p:=CharacteristicFiniteField(isog);
    a:=Ilog(p,FiniteField(isog));
    n:=AbsoluteDimension(Algebra(ZFVOrder(isog)));
    _,_,_,_,_,_,_,_,_,Adata:=DieudonneAlgebraCommEndAlg(isog);
    _,_,mAW,_:=Explode(Adata); // mAW : A -> L^n, the coordinates in the basis 1,pi_A,...,pi_A^(n-1)
    nus,place,slot:=pAdicEmbeddingsData(isog);
    // lambda(c) for c in L, as an element of Om (the constant term apart: Magma evaluates 0^0 to O(1))
    lam_val:=function(c,l)
        cs:=Eltseq(c);
        return (Om!cs[1])+&+[ Om | (Om!cs[k])*l^(k-1) : k in [2..#cs] ];
    end function;
    // an element of Om has positive valuation / is a unit, as far as its precision tells
    is_pos:=func< y | AbsolutePrecision(y) ge 1 and (IsWeaklyZero(y) or Valuation(y) gt 0) >;
    is_unit:=func< y | not IsWeaklyZero(y) and Valuation(y) eq 0 and AbsolutePrecision(y) ge 1 >;

    off:=[ -1 : j in [1..#nus] ];
    for j in [1..#nus] do
        nu:=nus[j];
        if not is_inert(isog,nu) or IsEven(RamificationIndex(nu)) then
            continue j;
        end if;
        g_nu:=GCD(a,InertiaDegree(nu));
        PPs:=PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu);
        assert #PPs eq g_nu;
        k0:=rep{ k : k in [1..#place] | place[k] eq j and slot[k] eq 0 };
        r:=Om!Fvals[k0]; // phi_nu(F)
        // the component ii of an element of A, as in ramified_sign_data
        ev:=function(z,ii)
            cs:=Eltseq(mAW(z));
            l:=lam[(ii mod a)+1];
            return lam_val(cs[1],l)+&+[ Om | lam_val(cs[k],l)*r^(k-1) : k in [2..#cs] ];
        end function;
        // kers[ii+1] is the index c such that PP[c] is the kernel of ev_ii: ev_ii has positive valuation on all
        // of PP[c], and is a unit at some element of each other place
        kers:=[];
        for ii in [0..g_nu-1] do
            cs:=[];
            for c in [0..g_nu-1] do
                vals:=[ ev(z,ii) : z in ZBasis(PPs[c+1]) ];
                if forall{ y : y in vals | is_pos(y) } then
                    Append(~cs,c);
                elif not exists{ y : y in vals | is_unit(y) } then
                    return false,off; // the precision does not decide
                end if;
            end for;
            assert #cs eq 1; // the kernel of ev_ii is exactly one of the places of A above nu
            Append(~kers,cs[1]);
        end for;
        // THE NUMBERING 2): the component i is PP[c0-i]. This checks that the order of the places of A matches the
        // order of the roots lam, that is, that both are taken for the same Frobenius (visible only if g_nu>2).
        c0:=kers[1];
        assert forall{ ii : ii in [0..g_nu-1] | kers[ii+1] eq (c0-ii) mod g_nu };
        off[j]:=c0;
    end for;
    return true,off;
end function;

ramified_sign_data:=function(isog,prec)
// Computes, with the p-adic embeddings taken at precision prec, the data of the local signs at every place
// nu of E above p which is fixed by the CM-involution and ramified over E^+. All such places are treated
// together, because the roots Pi_m of -p have to be compatible choices for all of them (top of the file).
// Returns
//      ok   : false if prec was too small for some residue; the other values are then meaningless,
//      kk   : the residue field in which the signs are computed,
//      base : base[i] is the product (-1)^(f_nu*e_nu/2)*red(delta_1)^((q_nu-1)/2)*red(A_nu/sqrt(-p)^f_nu)^q_nu
//             of the factors of c_v at the place nus[i] which do not involve the CM-type; it is 0 if
//             nus[i] is not a ramified place,
//      rho  : rho[i][k] is the residue rho_psi of the embedding psi=HomsToC(E)[k] if psi induces nus[i]
//             and nus[i] is ramified, and 0 otherwise,
//      off  : the constants u of the inert places with e_nu odd, computed with the same lambda, as returned by
//             inert_offsets (THE CONSTANT u, top of the file). They are used, with this lambda, also when there is
//             no ramified place, and then at p=2 too.
    p:=CharacteristicFiniteField(isog);
    a:=Ilog(p,FiniteField(isog));
    E:=Algebra(ZFVOrder(isog));
    F:=PrimitiveElement(E);
    n:=AbsoluteDimension(E);
    L,_,_,_,_,_,_,Delta_map,_,Adata:=DieudonneAlgebraCommEndAlg(isog);
    _,_,mAW,_:=Explode(Adata); // mAW : A -> L^n, the coordinates in the basis 1,pi_A,...,pi_A^(n-1)
    bar_onA:=BarOnDieudonneAlgebra(isog);
    hL:=DefiningPolynomial(L);
    nus,place,slot:=pAdicEmbeddingsData(isog);

    // The ambient field Om: the field of the p-adic roots, extended so that it contains the roots of the
    // defining polynomial of L and the roots Pi_m of -p of Prop. 4.9. The formula needs one root Pi_m of
    // -p for every ramification index m=e_nu of a ramified place, compatibly (Pi_(k*m)^k=Pi_m), together
    // with sqrt(-p)=Pi_2. One root Pi_M of -p with M the least common multiple of the e_nu gives all of
    // them at once, by Pi_m:=Pi_M^(M/m): the compatibility is then automatic. Every e_nu at a ramified
    // place is even, because E_nu/E_v^+ is ramified quadratic, so M is even and sqrt(-p)=Pi_M^(M/2).
    Fvals:=pAdicEmbeddingValues(isog,F,prec);
    K0:=Parent(Fvals[1]);
    d_unr:=a div GCD(a,AbsoluteInertiaDegree(K0));
    K1:=d_unr gt 1 select UnramifiedExtension(K0,d_unr) else K0;
    ram_nus:=[ nu : nu in nus | IsConjugateStable(nu) and not is_inert(isog,nu) ];
    assert forall{ nu : nu in ram_nus | IsEven(RamificationIndex(nu)) };
    if #ram_nus eq 0 then
        // no ramified place: only the constants u of the inert places are computed, which need no root of -p
        Om:=K1;
    else
        M:=LCM([ RamificationIndex(nu) : nu in ram_nus ]);
        // A root Pi_M of y^M+p: in K1 if there is one, and otherwise in the extension of K1 defined by an
        // irreducible factor. That factor need be neither Eisenstein nor inertial (it is not, for instance,
        // for y^6+3 over the field of the roots of x^6-9*x^3+27), so ext< | > cannot be used; LocalField
        // accepts any irreducible polynomial and RamifiedRepresentation turns the result into a p-adic field.
        PK1<y>:=PolynomialRing(K1);
        rts:=Roots(y^M+p);
        if #rts gt 0 then
            Om:=K1;
            PiM:=rts[1][1];
        else
            LA:=LocalField(K1,Factorisation(y^M+p)[1][1]);
            Om,mLA:=RamifiedRepresentation(LA);
            PiM:=mLA(LA.1);
        end if;
        PiM:=Om!PiM;
        // Pi_M^M=-p, to the available precision. That is Precision(Om), the precision to which the defining
        // polynomials of Om are known: Magma can give PiM^M a larger absolute precision (its relative precision
        // plus its valuation), and then PiM^M+p can be nonzero beyond Precision(Om). For instance, for
        // x^8-2*x^7+10*x^5-25*x^4+50*x^3-250*x+625 over F_5 (M=4), PiM^M+p has valuation Precision(Om)+2 and
        // absolute precision Precision(Om)+4, at every precision of the p-adic roots.
        z:=PiM^M+p;
        assert IsWeaklyZero(z) or Valuation(z) ge Precision(Om);
        Pi:=PiM^(M div 2); // sqrt(-p)=Pi_2
    end if;
    OOm:=RingOfIntegers(Om);
    kk,red_map:=ResidueClassField(OOm);
    N:=Degree(kk); // the residue field is F_(p^N)
    // a unit whose residue is determined by the available precision
    is_unit:=func< y | not IsWeaklyZero(y) and Valuation(y) eq 0 and AbsolutePrecision(y) ge 1 >;

    // The roots of the defining polynomial of L in Om, ordered so that lam[i+1]=sigma^i(lam[1]), that is
    // red(lam[i+1])^p=red(lam[i]): sigma is the geometric Frobenius, so on the residues it is the inverse
    // of x:->x^p. The choice of lam[1], which is the embedding lambda of L, is free. For a=1 we have L=Q,
    // the defining polynomial is x and the only root is 0.
    roots_hL:=a eq 1 select [Om!0] else [ rr[1] : rr in Roots(PolynomialRing(Om)!hL) ];
    assert #roots_hL eq a;
    lam:=[roots_hL[1]];
    for i in [2..a] do
        nxt:=[ y : y in roots_hL | red_map(OOm!y)^p eq red_map(OOm!lam[i-1]) ];
        assert #nxt eq 1;
        Append(~lam,nxt[1]);
    end for;
    // lambda(c) for c in L, as an element of Om: c is a polynomial in L.1, which is a root of hL. The
    // constant term is treated apart, since Magma evaluates 0^0 to O(1) and not to 1.
    lam_val:=function(c,l)
        cs:=Eltseq(c);
        return (Om!cs[1])+&+[ Om | (Om!cs[k])*l^(k-1) : k in [2..#cs] ];
    end function;

    base:=[ kk | 0 : i in [1..#nus] ];
    rho:=[ [ kk | 0 : k in [1..n] ] : i in [1..#nus] ];
    for i in [1..#nus] do
        nu:=nus[i];
        if not IsConjugateStable(nu) or is_inert(isog,nu) then
            continue i;
        end if;
        f_nu:=InertiaDegree(nu);
        e_nu:=RamificationIndex(nu);
        g_nu:=GCD(a,f_nu);
        q_nu:=p^f_nu;
        assert IsEven(e_nu); // E_nu/E_v^+ is ramified quadratic
        // the anchor phi_nu: an embedding inducing nu and lying in the slot 0. The slot 0 has e_nu
        // embeddings, and any of them gives the same sign (top of the file), so we take the first of them.
        k0:=rep{ k : k in [1..n] | place[k] eq i and slot[k] eq 0 };
        r:=Om!Fvals[k0]; // phi_nu(F)
        // the component ii of an element of A, see the top of the file
        ev:=function(z,ii)
            cs:=Eltseq(mAW(z));
            l:=lam[(ii mod a)+1];
            return lam_val(cs[1],l)+&+[ Om | lam_val(cs[k],l)*r^(k-1) : k in [2..#cs] ];
        end function;
        assert IsWeaklyZero(ev(Delta_map(F),0)-r); // ev_0 extends phi_nu on E

        // alpha and delta at nu, with a precision exceeding every valuation read below
        alpha,delta_inv:=alpha_delta_at_place(isog,nu,a+g_nu+2);
        // a uniformizer at nu, which is a unit at the other places above p, and its norm to E^+
        t_nu:=UniformizersInQFAt_p(isog,[nu])[1];
        tvals:=[ Om!y : y in pAdicEmbeddingValues(isog,t_nu,prec) ];
        tbar:=Om!pAdicEmbeddingValues(isog,t_nu*ComplexConjugate(t_nu),prec)[k0];
        w:=Valuation(tvals[k0]); // the valuation in Om of an element of valuation 1 at nu
        assert w gt 0;

        // A_nu = prod_(j<f_nu) ev_j(alpha_g), with ev_j(alpha_g)=p/ev_(j+1)(bar(alpha)) (the bridge)
        A_nu:=&*[ p/ev(bar_onA(alpha),j+1) : j in [0..f_nu-1] ];
        assert Valuation(A_nu) eq f_nu*(w*e_nu div 2); // val_nu(A_nu)=n_nu/2=e_nu*f_nu/2
        // delta_1 = (delta)_0/(varpi_nu*bar(varpi_nu))^(d_0/2); the intrinsics return delta^-1
        d0_val:=-Valuation(ev(delta_inv,0));
        assert d0_val mod w eq 0;
        d0:=d0_val div w; // d_0 = val_nu((delta)_0)
        assert IsEven(d0); // (delta)_0 lies in the subfield fixed by the involution (Prop. 4.5(b))
        delta_1:=(1/ev(delta_inv,0))/tbar^(d0 div 2);
        // x_psi = psi(varpi_nu)/Pi_(e_nu) is a unit: both have valuation 1/e_nu. Dividing by Pi_(e_nu) is
        // what makes the residues usable: s fixes Pi_(e_nu) (its residue, which is all we use), so
        // s^j(psi(varpi_nu)) = Pi_(e_nu)*s^j(x_psi) and rho_psi = red(x_(phi_nu))*red(x_psi)^(-p^-j).
        xs:=[ tvals[k]/PiM^(M div e_nu) : k in [1..n] ];

        // every residue below must be determined by the available precision, otherwise prec is increased
        if not (is_unit(delta_1) and is_unit(A_nu/Pi^f_nu) and
                forall{ k : k in [1..n] | place[k] ne i or is_unit(xs[k]) }) then
            return false,kk,base,rho,[ Integers() | ];
        end if;
        base[i]:=(kk!(-1))^((f_nu*e_nu) div 2)*red_map(OOm!delta_1)^((q_nu-1) div 2)*
                 red_map(OOm!(A_nu/Pi^f_nu))^q_nu;
        for k in [1..n] do
            if place[k] eq i then
                // rho_psi=red(x_(phi_nu))*red(x_psi)^(-p^-j) for psi in the slot j, computed in F_(p^N)
                e_inv:=p^((N-(slot[k] mod N)) mod N);
                rho[i][k]:=red_map(OOm!xs[k0])*red_map(OOm!xs[k])^(-e_inv);
                // rho_psi is a root of unity whose order divides the prime-to-p part of e_nu (Prop. 4.9);
                // for e_nu=2 it is a sign (Cor. 4.10)
                assert rho[i][k]^e_nu eq kk!1;
            end if;
        end for;
    end for;
    // the constants u of the inert places with e_nu odd, with the same lambda (THE CONSTANT u, top of the file)
    ok,off:=inert_offsets(isog,Om,lam,Fvals);
    return ok,kk,base,rho,off;
end function;

prop49_data:=function(isog)
// Returns the data <kk,base,rho,off> of ramified_sign_data for the whole isogeny class, computed once and stored in
// the attribute RamifiedSignData. The precision of the p-adic embeddings is doubled until every residue and every
// valuation read is determined, as pAdicEmbeddingsData does for the precision of the complex roots.
    if not assigned isog`RamifiedSignData then
        prec:=60;
        repeat
            error if prec gt 2^10*60, "the precision needed by the signs at the ramified places is too large";
            ok,kk,base,rho,off:=ramified_sign_data(isog,prec);
            vprint AdmissibleCMType : "prop49_data : precision",prec,ok select "enough" else "too small";
            prec:=2*prec;
        until ok;
        isog`RamifiedSignData:=<kk,base,rho,off>;
    end if;
    return isog`RamifiedSignData;
end function;

general_data:=function(isog)
// Returns the data <ram,ks0,signs0,off> of general_ramified_signs (LocalSigns.m) for the whole isogeny class,
// computed once and stored in the attribute RamifiedSignDataGeneral. The precision of the p-adic roots is doubled
// until every check which depends on it passes.
    if not assigned isog`RamifiedSignDataGeneral then
        prec:=60;
        repeat
            error if prec gt 2^10*60, "the precision needed by the signs at the ramified places is too large";
            ok,ram,ks0,signs0,off:=general_ramified_signs(isog,prec);
            vprint AdmissibleCMType : "general_data : precision",prec,ok select "enough" else "too small";
            prec:=2*prec;
        until ok;
        isog`RamifiedSignDataGeneral:=<ram,ks0,signs0,off>;
    end if;
    return isog`RamifiedSignDataGeneral;
end function;

/////////////////////////////////////////////////////
// The sign at an inert place
/////////////////////////////////////////////////////

intrinsic LocalSignAtInertPlace(isog::IsogenyClassFq, PHI::AlgEtQCMType, nu::AlgEtQIdl : UseGeneralRecipe:=false) -> RngIntElt
{Given a CM-type PHI and a place nu of the commutative endomorphism algebra E above p which is inert over E^+, that is, fixed by the CM-involution and not ramified over E^+, returns the local sign c_v(delta), which is 1 or -1, of the pair (delta,PHI) at the place v of E^+ below nu, where delta is the element used for the duality. If PHI satisfies the Shimura-Taniyama condition, the sign is 1 at every non-split place if and only if the pair is admissible, up to the global obstruction group X; for the other CM-types see IsAdmissibleCMType. Flipping one conjugate pair of embeddings of PHI inducing nu changes the sign.
The slots of the embeddings are the ones of pAdicEmbeddingsData, which fixes an identification of an algebraic closure of Qp with C.
If the ramification index e_nu of nu over Qp is odd, the sign depends on the numbering of the components of the Dieudonne algebra at nu, which is fixed by the embedding of L into an algebraic closure of Qp chosen for the signs at the ramified places: so the sign is meaningful only together with the signs at the ramified places computed with the same recipe, that is, with the same value of the parameter UseGeneralRecipe (see LocalSignAtRamifiedPlace; it is ignored for p=2).}
    require IsConjugateStable(nu) : "nu must be fixed by the CM-involution: at a split place every symbol is trivial";
    require is_inert(isog,nu) : "nu must be inert over E^+: at a ramified place use LocalSignAtRamifiedPlace";
    vprint AdmissibleCMType : "LocalSignAtInertPlace : start";
    p:=CharacteristicFiniteField(isog);
    a:=Ilog(p,FiniteField(isog));
    bar_onA:=BarOnDieudonneAlgebra(isog);
    f_nu:=InertiaDegree(nu);
    e_nu:=RamificationIndex(nu);
    g_nu:=GCD(a,f_nu);
    assert IsEven(f_nu); // nu is inert over v, so f_nu=2*f_v
    f_v:=f_nu div 2;
    PPs:=PlacesOfDieudonneAlgebraSortedBySigmaAbovePlaceOfQF(isog,nu);
    assert #PPs eq g_nu;

    // alpha and delta at nu. The precision has to be larger than every valuation that we read below: the
    // valuations of delta are at most (g_nu-1)*e_nu and those of alpha at most a*e_nu/2.
    m:=a+g_nu+2;
    alpha,delta_inv:=alpha_delta_at_place(isog,nu,m);
    // The valuations in the 0-based numbering of the places of A above nu: dvals[c+1] and abvals[c+1] are the
    // ones of delta and of bar(alpha) at PP[c]. The intrinsics return delta^-1, which is integral.
    dvals:=[ -Valuation(delta_inv,P) : P in PPs ];
    abvals:=[ Valuation(bar_onA(alpha),P) : P in PPs ];
    avals:=[ Valuation(alpha,P) : P in PPs ];
    // the lifts are correct only modulo the m-th power of the places: the valuations must stay below that
    assert forall{ v : v in dvals cat abvals cat avals | Abs(v) lt e_nu*m };
    // the sum of the valuations of alpha over the slots is n_nu/2
    assert &+[ avals[(j mod g_nu)+1] : j in [0..f_nu-1] ] eq (e_nu*f_nu) div 2;

    phic:=SlotCounts(isog,PHI,nu); // phic[j+1]=|PHI|_j, for j in [0..f_nu-1]
    assert &+phic eq (e_nu*f_nu) div 2;
    // at an inert place a conjugate pair of embeddings lies in the slots j and j+f_v
    assert forall{ j : j in [0..f_nu-1] | phic[(j mod f_nu)+1]+phic[((j+f_v) mod f_nu)+1] eq e_nu };

    // the valuations depend only on the component, that is, on the index modulo g_nu
    D:=func< j | dvals[(((j mod g_nu)+g_nu) mod g_nu)+1] >;
    Ab:=func< j | abvals[(((j mod g_nu)+g_nu) mod g_nu)+1] >;
    Ph:=func< j | phic[(((j mod f_nu)+f_nu) mod f_nu)+1] >;
    // The constant u (THE CONSTANT u, at the top of the file). If e_nu is even the sign does not depend on it, and
    // u=0. Otherwise u=c0, the index of the kernel of lambda(x)phi_nu among the PP[c], with the lambda of the signs at
    // the ramified places: that is, of the general recipe if it is the one in use and there is a ramified place,
    // and of the data of Prop. 4.9 otherwise (with no ramified place any lambda will do, as long as it is the same
    // at every inert place, and the data of Prop. 4.9 are the cheaper).
    u:=0;
    if IsOdd(e_nu) then
        i:=Index(pAdicEmbeddingsData(isog),nu);
        assert i ne 0;
        off:=[ Integers() | ];
        if p eq 2 or UseGeneralRecipe then
            off:=general_data(isog)[4]; // empty if there is no ramified place
        end if;
        if #off eq 0 then
            off:=prop49_data(isog)[4];
        end if;
        u:=off[i];
        assert u in [0..g_nu-1];
    end if;
    // the exponent of the formula
    expo:=func< K | D(K) + &+[ Ph(u-k)+Ab(k-1) : k in [K-f_v+1..K] ] - f_v*e_nu >;
    // The exponent does not depend on K. This follows from the two identities asserted above,
    // d(j+1)-d(j)=a_j+bar(a)_j-e_nu and |PHI|_j+|PHI|_(j+f_v)=e_nu, which give
    // exponent(j+1)-exponent(j)=-2*|PHI|_j: so it is a check of those, not of the numbering.
    assert2 #{ expo(K) mod 2 : K in [0..f_nu-1] } eq 1;
    vprint AdmissibleCMType : "LocalSignAtInertPlace : end";
    return IsEven(expo(0)) select 1 else -1;
end intrinsic;

/////////////////////////////////////////////////////
// The sign at a ramified place
/////////////////////////////////////////////////////

intrinsic LocalSignAtRamifiedPlace(isog::IsogenyClassFq, PHI::AlgEtQCMType, nu::AlgEtQIdl : UseGeneralRecipe:=false) -> RngIntElt
{Given a CM-type PHI and a place nu of the commutative endomorphism algebra E above p which is ramified over E^+, that is, fixed by the CM-involution and trivial on the residue field, returns the local sign c_v(delta), which is 1 or -1, of the pair (delta,PHI) at the place v of E^+ below nu, where delta is the element used for the duality. If PHI satisfies the Shimura-Taniyama condition, the sign is 1 at every non-split place if and only if the pair is admissible, up to the global obstruction group X; for the other CM-types see IsAdmissibleCMType. Flipping one conjugate pair of embeddings of PHI inducing nu changes the sign.
The ramification index of nu over Qp is arbitrary, wild ramification included. For odd p the sign is computed by Prop. 4.9 of the delta-note; for p=2, or if the parameter UseGeneralRecipe is true, by the general recipe of Section 4.4 of the delta-note (LocalSigns.m), which is slower. The parameter is ignored for p=2.
The slots of the embeddings are the ones of pAdicEmbeddingsData, which fixes an identification of an algebraic closure of Qp with C. The choices which normalize the signs (the roots of -p for Prop. 4.9, the element omega_0 for the general recipe) are made once for the whole isogeny class, so only the product of the signs over all the places is meaningful, and the two recipes can give signs differing by such a common factor: they give the same admissible CM-types.}
    p:=CharacteristicFiniteField(isog);
    require IsConjugateStable(nu) : "nu must be fixed by the CM-involution: at a split place every symbol is trivial";
    require not is_inert(isog,nu) : "nu must be ramified over E^+: at an inert place use LocalSignAtInertPlace";
    nus,place,_:=pAdicEmbeddingsData(isog);
    i:=Index(nus,nu);
    require i ne 0 : "nu must be a place of the commutative endomorphism algebra above p";
    vprint AdmissibleCMType : "LocalSignAtRamifiedPlace : start";

    // At p=2, or if asked for, the general recipe of LocalSigns.m. It computes the signs of one CM-type PHI0 at
    // all the ramified places at once, and Prop. 4.7 of the delta-note gives those of PHI: the sign at nu changes
    // with each conjugate pair of embeddings inducing nu on which PHI and PHI0 differ, that is, with each embedding
    // of PHI inducing nu which is not in PHI0. For a PHI which does not satisfy the Shimura-Taniyama condition this
    // is the sign of a Shimura-Taniyama CM-type differing from PHI only at split places (THE VERDICT 2), at the top).
    if p eq 2 or UseGeneralRecipe then
        ram,ks0,signs0:=Explode(general_data(isog));
        j:=Index(ram,i);
        assert j ne 0;
        ks:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI) ];
        k:=#[ k1 : k1 in ks | place[k1] eq i and not k1 in ks0 ];
        vprint AdmissibleCMType : "LocalSignAtRamifiedPlace : end";
        return signs0[j]*(-1)^k;
    end if;

    // Prop. 4.9. The part of the signs which does not depend on the CM-type, computed once for the whole isogeny
    // class (prop49_data).
    kk,base,rho:=Explode(prop49_data(isog));

    f_nu:=InertiaDegree(nu);
    e_nu:=RamificationIndex(nu);
    q_nu:=p^f_nu;
    ks:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI) ];
    // The formula is applied to PHI itself, not to its conjugate (THE NUMBERING 1), at the top of the file): the
    // product is over PHI cap Sigma_nu, which has one embedding of each of the n_nu/2 conjugate pairs of Sigma_nu.
    kphi:=[ k : k in ks | place[k] eq i ];
    assert #kphi eq (e_nu*f_nu) div 2;
    c:=base[i]*&*[ kk | rho[i][k]^(-q_nu) : k in kphi ];
    assert c in {kk!1,kk!-1}; // the whole product must be a sign: a check on the whole computation
    vprint AdmissibleCMType : "LocalSignAtRamifiedPlace : end";
    return c eq kk!1 select 1 else -1;
end intrinsic;

/////////////////////////////////////////////////////
// Admissible CM-types
/////////////////////////////////////////////////////

intrinsic IsAdmissibleCMType(isog::IsogenyClassFq, PHI::AlgEtQCMType : UseGeneralRecipe:=false) -> BoolElt
{Returns whether the pair (delta,PHI) is admissible, where delta is the element used by the package for the duality: that is, whether the duality given by delta and the positivity given by the CM-type PHI come from the same polarization, so that PHI is the CM-type to use to test the positivity of the polarizations. The criterion is the one of Theorem 4.2 and Propositions 3.14 and 3.15 of the delta-note: the vector ob(delta,PHI) must lie in the obstruction group X. The i-th coordinate of ob(delta,PHI) is the product of the local signs at the non-split places of the i-th component of E, multiplied by (-1)^k, where k is the number of conjugate pairs of embeddings of that component, all inducing split places, which have to be exchanged to make PHI satisfy the Shimura-Taniyama condition (k=0 if PHI satisfies it). If X is everything, then every CM-type is admissible and no sign is computed.
If UseGeneralRecipe is true, the signs at the ramified places are computed by the general recipe of the delta-note also when p is odd (see LocalSignAtRamifiedPlace); the answer is the same.}
    X:=ObstructionGroup(isog);
    if Dimension(X) eq Degree(X) then
        return true; // every pair is admissible: Corollary 3.9 of the delta-note
    end if;
    // the local signs, which see only the embeddings inducing non-split places, and the parity of the pairs
    // at the split places on which PHI fails the Shimura-Taniyama condition (THE VERDICT, top of the file)
    return obstruction_vector(isog,local_signs(isog,PHI,UseGeneralRecipe))+split_parity_vector(isog,PHI) in X;
end intrinsic;

intrinsic AdmissibleCMType(isog::IsogenyClassFq) -> AlgEtQCMType
{Returns a CM-type PHI such that the pair (delta,PHI) is admissible, where delta is the element used by the package for the duality. It also satisfies the Shimura-Taniyama condition: it is obtained from one such CM-type by replacing, at every non-split place with local sign -1, one embedding by its conjugate, which changes only the sign at that place and preserves the condition (Proposition 4.7 of the delta-note). No search over the CM-types is needed. The output is stored in an attribute populated on demand.}
    if not assigned isog`AdmissibleCMType then
        vprint AdmissibleCMType : "AdmissibleCMType : start";
        PHI:=shimura_taniyama_type(isog);
        X:=ObstructionGroup(isog);
        if Dimension(X) ne Degree(X) then // otherwise every pair is admissible and no sign is needed
            E:=Algebra(ZFVOrder(isog));
            homs:=HomsToC(E);
            bar:=conjugate_homs(isog);
            nus,place:=pAdicEmbeddingsData(isog);
            ks:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI) ];
            signs:=local_signs(isog,PHI,false);
            ns:=non_split_places(isog);
            for j in [1..#ns] do
                if signs[j] eq -1 then
                    // replacing one embedding inducing nus[j] by its conjugate changes only the sign at it
                    i:=Index(nus,ns[j]);
                    k0:=rep{ k : k in ks | place[k] eq i };
                    ks:=[ k eq k0 select bar[k] else k : k in ks ];
                end if;
            end for;
            PHI:=CMType([ homs[k] : k in ks ]);
            assert IsShimuraTaniyama(isog,PHI);
            assert forall{ c : c in local_signs(isog,PHI,false) | c eq 1 };
        end if;
        vprint AdmissibleCMType : "AdmissibleCMType : end";
        isog`AdmissibleCMType:=PHI;
    end if;
    return isog`AdmissibleCMType;
end intrinsic;

intrinsic AllAdmissibleCMTypes(isog::IsogenyClassFq) -> SeqEnum[AlgEtQCMType]
{Returns all the CM-types PHI such that the pair (delta,PHI) is admissible, where delta is the element used by the package for the duality. The local signs are computed only for the CM-type PHI0 returned by AdmissibleCMType: by Theorem 4.2 of the delta-note, since (delta,PHI0) is admissible, a CM-type PHI is admissible if and only if the vector whose i-th coordinate is the number of conjugate pairs of embeddings of the i-th component of E on which PHI and PHI0 differ, modulo 2, lies in the obstruction group X. All the pairs are counted, also those inducing split places. There are 2^(g-t)*#X admissible CM-types (Corollary 4.8), where g is the dimension and t is the number of components of E.}
    PHIs:=AllCMTypes(isog);
    X:=ObstructionGroup(isog);
    if Dimension(X) eq Degree(X) then
        return PHIs; // every pair is admissible
    end if;
    vprint AdmissibleCMType : "AllAdmissibleCMTypes : start";
    PHI0:=AdmissibleCMType(isog); // (delta,PHI0) is admissible: ob(delta,PHI0)=0
    output:=[ PHI : PHI in PHIs | type_change_vector(isog,PHI,PHI0) in X ];
    // Corollary 4.8 of the delta-note: 2^(g-t)*#X admissible CM-types, with g=#PHI0 and t=Degree(X)
    g:=#Homs(PHI0);
    assert #PHIs eq 2^g and #output eq 2^(g-Degree(X)+Dimension(X));
    vprintf AdmissibleCMType : "AllAdmissibleCMTypes : end, %o of the %o CM-types are admissible\n",#output,#PHIs;
    return output;
end intrinsic;

/* TESTS

    printf "### Testing LocalSignAtInertPlace, LocalSignAtRamifiedPlace, IsAdmissibleCMType, AdmissibleCMType and AllAdmissibleCMTypes:";
    //AttachSpec("depends.spec"); AttachSpec("spec");
    SetAssertions(2);
    PP<x>:=PolynomialRing(Integers());
    // the places above p which are fixed by the CM-involution, split into ramified and inert over E^+
    conj_stable_places:=function(isog)
        OE:=MaximalOrder(DeligneAlgebra(isog));
        cs:=[ nu : nu in pAdicEmbeddingsData(isog) | IsConjugateStable(nu) ];
        ram:=[ nu : nu in cs | forall{ z : z in ZBasis(OE) | ComplexConjugate(z)-z in nu } ];
        return ram,[ nu : nu in cs | not nu in ram ];
    end function;
    // For each Weil polynomial, the set of the CM-types for which the product of the local signs over the
    // places which are not split is 1. For the first three classes this is exactly the set of the CM-types
    // which give the expected number of principal polarizations; for the last two the latter is larger,
    // because so is the obstruction group X. None of these classes has a split place above p, so every
    // CM-type satisfies the Shimura-Taniyama condition and the product of the signs is the whole obstruction.
    //  x^4+3*x^2+9              : one inert place over F_3
    //  x^4+3*x^3+6*x^2+9*x+9    : two ramified places over F_3
    //  x^4-3*x^2+9              : two ramified places over F_3
    //  x^4+9*x^2+81             : two ramified places over F_9
    //  x^4+3*x^3+18*x^2+27*x+81 : one ramified and one inert place over F_9
    // The last value is only a regression value: X is everything, and the inert place has e_nu=1, where the sign
    // depends on the numbering of the components (THE CONSTANT u, at the top of the file). It was [1,4] before
    // 2026-12-23, when the formula at the ramified place was applied to the conjugate CM-type.
    data:=[ <x^4+3*x^2+9,[2,3]>, <x^4+3*x^3+6*x^2+9*x+9,[2,3]>, <x^4-3*x^2+9,[1,4]>,
            <x^4+9*x^2+81,[1,4]>, <x^4+3*x^3+18*x^2+27*x+81,[2,3]> ];
    for d in data do
        isog:=IsogenyClass(d[1]);
        ram,inert:=conj_stable_places(isog);
        PHIs:=AllCMTypes(isog);
        signs:=[ [ LocalSignAtRamifiedPlace(isog,PHI,nu) : nu in ram ] cat
                 [ LocalSignAtInertPlace(isog,PHI,nu) : nu in inert ] : PHI in PHIs ];
        assert [ i : i in [1..#PHIs] | &*signs[i] eq 1 ] eq d[2];
        printf ".";
    end for;
    // Flipping one conjugate pair of embeddings of PHI at a place nu changes the sign at nu and leaves the
    // signs at the other places unchanged. This is what the rule which turns a Shimura-Taniyama CM-type
    // into an admissible one relies on. The class below has one ramified and one inert place.
    isog:=IsogenyClass(x^4+3*x^3+18*x^2+27*x+81);
    E:=DeligneAlgebra(isog);
    F:=PrimitiveElement(E);
    homs:=HomsToC(E);
    eps:=10^(-Precision(Codomain(homs[1])) div 2);
    bar:=[ rep{ k2 : k2 in [1..#homs] | Abs(ComplexConjugate(homs[k](F))-homs[k2](F)) lt eps } :
           k in [1..#homs] ];
    nus,place:=pAdicEmbeddingsData(isog);
    ram,inert:=conj_stable_places(isog);
    sign:=function(PHI,nu)
        return nu in ram select LocalSignAtRamifiedPlace(isog,PHI,nu) else LocalSignAtInertPlace(isog,PHI,nu);
    end function;
    for nu in ram cat inert do
        i:=Index(nus,nu);
        for PHI in AllCMTypes(isog) do
            ks:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI) ];
            k0:=rep{ k : k in ks | place[k] eq i };
            PHI_flip:=CMType([ homs[k eq k0 select bar[k] else k] : k in ks ]);
            assert sign(PHI_flip,nu) eq -sign(PHI,nu);
            assert forall{ nu2 : nu2 in ram cat inert | nu2 eq nu or sign(PHI_flip,nu2) eq sign(PHI,nu2) };
        end for;
        printf ".";
    end for;
    // The same at p=2, where the sign at a ramified place is computed by the general recipe of LocalSigns.m, on a
    // class of abelian threefolds over F_2 with one ramified and one inert place. At the ramified place this is
    // only a check of the bookkeeping, since the sign of PHI is derived from the one of a fixed CM-type by
    // Prop. 4.7; the recipe itself is tested in LocalSigns.m.
    isog:=IsogenyClass(x^6-4*x^5+8*x^4-12*x^3+16*x^2-16*x+8);
    E:=DeligneAlgebra(isog);
    F:=PrimitiveElement(E);
    homs:=HomsToC(E);
    eps:=10^(-Precision(Codomain(homs[1])) div 2);
    bar:=[ rep{ k2 : k2 in [1..#homs] | Abs(ComplexConjugate(homs[k](F))-homs[k2](F)) lt eps } :
           k in [1..#homs] ];
    nus,place:=pAdicEmbeddingsData(isog);
    ram,inert:=conj_stable_places(isog);
    assert #ram eq 1 and #inert eq 1;
    sign:=function(PHI,nu)
        return nu in ram select LocalSignAtRamifiedPlace(isog,PHI,nu) else LocalSignAtInertPlace(isog,PHI,nu);
    end function;
    for nu in ram cat inert do
        i:=Index(nus,nu);
        for PHI in AllCMTypes(isog) do
            ks:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI) ];
            k0:=rep{ k : k in ks | place[k] eq i };
            PHI_flip:=CMType([ homs[k eq k0 select bar[k] else k] : k in ks ]);
            assert sign(PHI_flip,nu) eq -sign(PHI,nu);
            assert forall{ nu2 : nu2 in ram cat inert | nu2 eq nu or sign(PHI_flip,nu2) eq sign(PHI,nu2) };
        end for;
        printf ".";
    end for;
    // The admissible CM-types. For each Weil polynomial, the set of the CM-types which are admissible,
    // which is the set of those for which the obstruction lies in X. The first three classes are the ones
    // above, where X is trivial or the diagonal, so that admissibility is the condition that the product
    // of the signs is 1; in the fourth one X is everything, so that every CM-type is admissible, which is
    // also the case for the fifth one, irreducible with g=3 odd (Corollary 3.9(1) of the delta-note).
    // The last one, x^6+343=(x^2+7)*(x^4-7*x^2+49) over F_7, has a split place: X is spanned by (1,0), the
    // only non-split place above 7 is the one of the first factor, and the two places of the second factor
    // above 7 are conjugate, of slope 1/2. So a CM-type is admissible if and only if its restriction to the
    // second factor satisfies the Shimura-Taniyama condition: 4 of the 8 CM-types, the ones which give the
    // expected number of principal polarizations, while the product of the local signs alone accepts all 8
    // (THE VERDICT 2), at the top of the file).
    // The last class, of abelian fourfolds over F_3, is a regression test for THE NUMBERING 1): E=E_1 x E_2,
    // X is spanned by (1,1), E_1 has one place above 3, ramified over E_1^+ with e_nu=2 and f_nu=1, and E_2 has a
    // pair of split places of degree 1 and slopes 0 and 1 and one place ramified over E_2^+ with e_nu=4 and
    // f_nu=1. The vector of the sums of the degrees [E_v^+:Qp] over the non-split places is (1,2), that is (1,0)
    // in F_2^2, which is not in X: applying the formulas to the conjugate CM-type, as the package did before
    // 2026-12-23, gives the 8 other CM-types. The expected ones are those for which the numbers of principal
    // polarizations are at least the numbers of Jacobians in the tables, by automorphism group.
    // The last class, of abelian fourfolds over F_4, is a regression test for THE CONSTANT u: E is a field, X=0, and
    // above 2 there are a pair of split places of degree 2 and slopes 0 and 1 and two inert places with e_nu=1 and
    // f_nu=2, where the sign depends on the numbering of the components. With the numbering taken at each place
    // separately, as the package did before 2026-12-23, it gave the 8 other CM-types. The expected ones are the
    // only ones for which the numbers of principal polarizations are at least the numbers of Jacobians in the
    // tables (24 against 14 with 2 automorphisms; the others give none with 2 automorphisms).
    data:=[ <x^4+3*x^2+9,[2,3]>, <x^4+3*x^3+6*x^2+9*x+9,[2,3]>, <x^4+9*x^2+81,[1,4]>,
            <x^4+3*x^3+18*x^2+27*x+81,[1,2,3,4]>, <x^6-x^5+15*x^3-25*x+125,[1..8]>, <x^6+343,[1,4,5,8]>,
            <x^8-4*x^7+6*x^6-6*x^5+9*x^4-18*x^3+54*x^2-108*x+81,[1,4,6,7,10,11,13,16]>,
            <x^8+3*x^7+x^6-12*x^5-36*x^4-48*x^3+16*x^2+192*x+256,[2,3,5,8,9,12,14,15]> ];
    for d in data do
        isog:=IsogenyClass(d[1]);
        PHIs:=AllCMTypes(isog);
        adm:=AllAdmissibleCMTypes(isog);
        assert [ i : i in [1..#PHIs] | exists{ PH : PH in adm | PH eq PHIs[i] } ] eq d[2];
        // the predicate, which computes the signs and the split parity of each CM-type, must agree with the
        // list, which computes the signs of one CM-type only and compares every CM-type with it
        assert [ i : i in [1..#PHIs] | IsAdmissibleCMType(isog,PHIs[i]) ] eq d[2];
        // the CM-type returned by AdmissibleCMType is admissible and satisfies the Shimura-Taniyama condition
        PHI:=AdmissibleCMType(isog);
        assert IsAdmissibleCMType(isog,PHI) and IsShimuraTaniyama(isog,PHI);
        assert exists{ PH : PH in adm | PH eq PHI };
        printf ".";
    end for;
    // The admissible CM-types do not depend on the precision at which alpha and delta are first asked for at
    // the places nu=bar(nu) at which bar fixes the places of A above nu, e.g. by the computation of the dual
    // varieties before the local signs. For x^4-9*x^3+54*x^2-243*x+729 over F_27 they were [2,3] or [1,4]
    // before 2026-12-17, depending on that precision: AlphaDualAtConjStablePlaceRhoId now computes alpha and
    // delta from scratch only at the precision of the local signs, and lifts them when a larger one is asked for.
    h:=x^4-9*x^3+54*x^2-243*x+729;
    isog:=IsogenyClass(h);
    PHIs:=AllCMTypes(isog);
    adm0:=[ i : i in [1..#PHIs] | exists{ PH : PH in AllAdmissibleCMTypes(isog) | PH eq PHIs[i] } ];
    assert adm0 in {[1,4],[2,3]};
    for M in [7,9,16] do
        isog:=IsogenyClass(h);
        _,rho_id,_:=SortPlacesOfQFAbove_p(isog);
        for nu in rho_id do
            _:=AlphaDualAtConjStablePlaceRhoId(isog,nu,M);
        end for;
        PHIs:=AllCMTypes(isog);
        adm:=[ i : i in [1..#PHIs] | exists{ PH : PH in AllAdmissibleCMTypes(isog) | PH eq PHIs[i] } ];
        assert adm eq adm0;
        printf ".";
    end for;
    SetAssertions(1);
    printf " all good!";
*/
