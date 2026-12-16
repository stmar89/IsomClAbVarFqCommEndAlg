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
// CM-type PHI come from the same polarization. Admissibility is decided by finitely many local signs
// c_v(delta) in {1,-1}, one for each place v of E^+ above p which is not split in E, modulo a global group X.
// This file computes the sign at an inert place. The places of slope different from 1/2 lie above split
// places, where every symbol is trivial, so no sign is needed on the etale and multiplicative parts.
//
// THE FORMULA. With the numbering of the components of A_nu and of the slots of nu fixed as below,
//      c_v(delta) = (-1)^(d_j + sum_(i=j)^(j+f_v-1) (|PHI|_i - a_i)),
// where f_v=f_nu/2 is the inertia degree of v, a_i and d_i are the valuations of alpha and of delta in the
// component i, and |PHI|_i is the number of embeddings of PHI inducing nu which lie in the slot i.
//
// THE NUMBERING. We use the arithmetic Frobenius tau, as everywhere in the package, while the formula above
// is stated for sigma=tau^-1. Two changes are needed.
// 1) The formula is applied to alpha_g=p/tau^-1(bar(alpha)) instead of alpha: the conjugate-linear map
//    x:->bar(x) turns our model into the one of the formula, with the same delta and with the CM-type
//    replaced by its conjugate, which does not change admissibility.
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
// embedding which pAdicEmbeddingsData calls the slot 0.
//
// WHY WE MAY TAKE u=0. The constant u is not determined by the package data: the numbering above refers to
// L as a subfield of an algebraic closure of Qp, while here L is an abstract number field, so an embedding
// of L has to be chosen, and changing it by tau^t renumbers the components by t, that is, replaces
// (alpha,delta) by (sigma^t(alpha),sigma^t(delta)). Since
//      sum_(i=j)^(j+f_v-1) |PHI|_i  changes by e_nu-2*|PHI|_j = e_nu  modulo 2  when j increases by 1,
// such a renumbering changes the exponent by t*e_nu modulo 2. This is exactly the effect of rescaling by p^-t
// the element omega_0 which normalizes the signs: at an inert place E_nu/E_v^+ is unramified, so the
// ramification index of E_v^+ over Qp is e_nu. Rescaling omega_0 by r multiplies the reference delta_PHI by r,
// hence it moves the vector of the local signs inside its class modulo X, because the symbols of the rational
// numbers belong to X. Since admissibility is a condition modulo X, the renumbering changes neither the
// answer nor the CM-type obtained by flipping a conjugate pair at each place with sign -1. So any fixed
// choice of u is correct, and we take u=0.

declare verbose AdmissibleCMType,2;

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

/////////////////////////////////////////////////////
// The sign at an inert place
/////////////////////////////////////////////////////

intrinsic LocalSignAtInertPlace(isog::IsogenyClassFq, PHI::AlgEtQCMType, nu::AlgEtQIdl) -> RngIntElt
{Given a CM-type PHI and a place nu of the commutative endomorphism algebra E above p which is inert over E^+, that is, fixed by the CM-involution and not ramified over E^+, returns the local sign c_v(delta), which is 1 or -1, of the pair (delta,PHI) at the place v of E^+ below nu, where delta is the element used for the duality. The sign is 1 at every non-split place if and only if the pair is admissible, up to the global obstruction group X. Flipping one conjugate pair of embeddings of PHI inducing nu changes the sign.
The slots of the embeddings are the ones of pAdicEmbeddingsData, which fixes an identification of an algebraic closure of Qp with C.}
    require IsConjugateStable(nu) : "nu must be fixed by the CM-involution: at a split place every symbol is trivial";
    require is_inert(isog,nu) : "nu must be inert over E^+: the sign at a ramified place is not implemented";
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
    // the exponent of the formula, with u=0 as explained in the comments at the top of the file
    expo:=func< K | D(K) + &+[ Ph(-k)+Ab(k-1) : k in [K-f_v+1..K] ] - f_v*e_nu >;
    // The exponent does not depend on K. This follows from the two identities asserted above,
    // d(j+1)-d(j)=a_j+bar(a)_j-e_nu and |PHI|_j+|PHI|_(j+f_v)=e_nu, which give
    // exponent(j+1)-exponent(j)=-2*|PHI|_j: so it is a check of those, not of the numbering.
    assert2 #{ expo(K) mod 2 : K in [0..f_nu-1] } eq 1;
    vprint AdmissibleCMType : "LocalSignAtInertPlace : end";
    return IsEven(expo(0)) select 1 else -1;
end intrinsic;
