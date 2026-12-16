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
// This file computes the sign at an inert place, and at a ramified place when p is odd and e_nu=2. The
// places of slope different from 1/2 lie above split places, where every symbol is trivial, so no sign is
// needed on the etale and multiplicative parts.
//
// THE FORMULA AT AN INERT PLACE. With the numbering of the components of A_nu and of the slots of nu fixed
// as below,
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
//
// THE FORMULA AT A RAMIFIED PLACE (delta-note Prop. 4.9; implemented for p odd and e_nu=2, which is
// Cor. 4.10). Let nu be fixed by the CM-involution and ramified over the place v of E^+ below it, let
// q_nu=p^f_nu, and fix a square root Pi of -p. Then, up to a common factor (r,E/E^+)_v with one r in Zp^*,
//      c_v(delta) = (-1)^(f_nu*e_nu/2) * red(delta_1)^((q_nu-1)/2) * red(A_nu/Pi^f_nu)^q_nu
//                                      * prod_(psi in PHI cap Sigma_nu) rho_psi^(-q_nu),
// where red(x) is the residue of a unit x and
//      A_nu     = ( alpha*sigma(alpha)*...*sigma^(f_nu-1)(alpha) )_0,
//      delta_1  = (delta)_0 / (varpi_nu*bar(varpi_nu))^(d_0/2),     d_0 = val_nu( (delta)_0 ),
//      rho_psi  = red( phi_nu(varpi_nu) / s^j(psi(varpi_nu)) )      for psi in the slot j of nu.
// Here ( )_0 is the component 0 of A at nu, varpi_nu is a uniformizer of E_nu, phi_nu is an embedding
// inducing nu which lies in the slot 0, and s is a lift of the Frobenius of Qp^ur fixing Pi.
//
// HOW EACH PIECE IS COMPUTED. The same bridge as above is used: the formula is applied to
// alpha_g=p/tau^-1(bar(alpha)) and to the conjugate CM-type.
// 1) The ambient field. We start from the ring of the p-adic roots fixed by pAdicEmbeddingsData, so that
//    places and slots are the ones of the package, adjoin the unramified extension containing the roots of
//    the defining polynomial of L, and adjoin Pi. The square root Pi is chosen ONCE for the whole isogeny
//    class: replacing Pi by -Pi multiplies c_v by (-1)^f_nu at every ramified place at the same time, which
//    is exactly the common factor (r,E/E^+)_v that Prop. 4.9 leaves undetermined. This is why all the
//    ramified places are computed together and cached in one attribute.
// 2) The components of A. Writing x in A as a polynomial in pi_A with coefficients in L (the isomorphism
//    mAW of DieudonneAlgebraCommEndAlg), the component i of x at nu is
//         ev_i(x) = sum_k lambda_i(c_k)*r^k,     r = phi_nu(F),  lambda_i = sigma^i(lambda),
//    because the identification of the delta-note is theta\otimes beta:->(sigma^i(theta)phi_nu(beta))_i.
//    Hence ev_i(sigma(x))=ev_(i+1)(x) and
//         A_nu = prod_(j<f_nu) ev_j(alpha_g),    ev_j(alpha_g) = p/ev_(j+1)(bar(alpha)),
//    so no implementation of sigma on A is needed. The embedding lambda of L may be chosen freely, by
//    Lemma 3 of the omega_0 note, and so may the anchor phi_nu among the two embeddings of the slot 0:
//    replacing phi_nu by its conjugate multiplies both red(A_nu/Pi^f_nu) and the product of the rho_psi
//    by (-1)^f_nu.
// 3) The residues. s acts on the residues as x:->x^(1/p), so red(s^j(y))=red(y)^(p^-j) for a unit y. With
//    x_psi:=psi(varpi_nu)/Pi, which is a unit because e_nu=2, this gives
//         rho_psi = red(x_(phi_nu))*red(x_psi)^(-p^-j),
//    and no lift s has to be constructed. For e_nu=2 every rho_psi is 1 or -1 (Cor. 4.10), and the whole
//    product is a sign, which is asserted: it is a strong check on the computation.

declare verbose AdmissibleCMType,2;

// The data of the signs at the ramified places: <kk,base,rho>, see ramified_sign_data below. It is stored
// for the whole isogeny class because the square root of -p must be the same at every ramified place.
declare attributes IsogenyClassFq : RamifiedSignData;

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

ramified_sign_data:=function(isog,prec)
// Computes, with the p-adic embeddings taken at precision prec, the data of the local signs at every place
// nu of E above p which is fixed by the CM-involution and ramified over E^+. All such places are treated
// together, because the square root Pi of -p has to be the same for all of them (see the top of the file).
// Returns
//      ok   : false if prec was too small for some residue; the other values are then meaningless,
//      kk   : the residue field in which the signs are computed,
//      base : base[i] is the product (-1)^(f_nu*e_nu/2)*red(delta_1)^((q_nu-1)/2)*red(A_nu/Pi^f_nu)^q_nu
//             of the factors of c_v at the place nus[i] which do not involve the CM-type; it is 0 if
//             nus[i] is not a ramified place,
//      rho  : rho[i][k] is the residue rho_psi of the embedding psi=HomsToC(E)[k] if psi induces nus[i]
//             and nus[i] is ramified, and 0 otherwise.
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
    // defining polynomial of L and a square root Pi of -p.
    Fvals:=pAdicEmbeddingValues(isog,F,prec);
    K0:=Parent(Fvals[1]);
    d_unr:=a div GCD(a,AbsoluteInertiaDegree(K0));
    K1:=d_unr gt 1 select UnramifiedExtension(K0,d_unr) else K0;
    is_sq,Pi:=IsSquare(K1!(-p));
    if is_sq then
        Om:=K1;
    else
        Om:=ext< K1 | Polynomial([K1 | p,0,1]) >; // y^2+p=0, that is y=sqrt(-p); Eisenstein, hence ramified
        Pi:=Om.1;
    end if;
    Pi:=Om!Pi;
    assert IsWeaklyZero(Pi^2+p); // Pi^2=-p, to the available precision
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
        assert e_nu eq 2; // Cor. 4.10; the intrinsics below refuse the other places
        // the anchor phi_nu: an embedding inducing nu and lying in the slot 0. The two embeddings of the
        // slot 0 are a conjugate pair and give the same sign, so we take the first of them.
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
        // x_psi = psi(varpi_nu)/Pi is a unit because e_nu=2
        xs:=[ tvals[k]/Pi : k in [1..n] ];

        // every residue below must be determined by the available precision, otherwise prec is increased
        if not (is_unit(delta_1) and is_unit(A_nu/Pi^f_nu) and
                forall{ k : k in [1..n] | place[k] ne i or is_unit(xs[k]) }) then
            return false,kk,base,rho;
        end if;
        base[i]:=(kk!(-1))^((f_nu*e_nu) div 2)*red_map(OOm!delta_1)^((q_nu-1) div 2)*
                 red_map(OOm!(A_nu/Pi^f_nu))^q_nu;
        for k in [1..n] do
            if place[k] eq i then
                // rho_psi=red(x_(phi_nu))*red(x_psi)^(-p^-j) for psi in the slot j, computed in F_(p^N)
                e_inv:=p^((N-(slot[k] mod N)) mod N);
                rho[i][k]:=red_map(OOm!xs[k0])*red_map(OOm!xs[k])^(-e_inv);
                assert rho[i][k] in {kk!1,kk!-1}; // for e_nu=2 every rho_psi is a sign (Cor. 4.10)
            end if;
        end for;
    end for;
    return true,kk,base,rho;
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

/////////////////////////////////////////////////////
// The sign at a ramified place
/////////////////////////////////////////////////////

intrinsic LocalSignAtRamifiedPlace(isog::IsogenyClassFq, PHI::AlgEtQCMType, nu::AlgEtQIdl) -> RngIntElt
{Given a CM-type PHI and a place nu of the commutative endomorphism algebra E above p which is ramified over E^+, that is, fixed by the CM-involution and trivial on the residue field, returns the local sign c_v(delta), which is 1 or -1, of the pair (delta,PHI) at the place v of E^+ below nu, where delta is the element used for the duality. The sign is 1 at every non-split place if and only if the pair is admissible, up to the global obstruction group X. Flipping one conjugate pair of embeddings of PHI inducing nu changes the sign.
The residue characteristic must be odd and nu must have ramification index 2 over Qp, so that the formula of the delta-note reduces to the one of its Cor. 4.10.
The slots of the embeddings are the ones of pAdicEmbeddingsData, which fixes an identification of an algebraic closure of Qp with C. The square root of -p which normalizes the signs is chosen once for the whole isogeny class, so only the product of the signs over all the places is meaningful.}
    p:=CharacteristicFiniteField(isog);
    require IsOdd(p) : "the residue characteristic must be odd: the case p=2 is not implemented";
    require IsConjugateStable(nu) : "nu must be fixed by the CM-involution: at a split place every symbol is trivial";
    require not is_inert(isog,nu) : "nu must be ramified over E^+: at an inert place use LocalSignAtInertPlace";
    require RamificationIndex(nu) eq 2 : "nu must have ramification index 2 over Qp: the case e_nu>2 is not implemented";
    nus,place,_:=pAdicEmbeddingsData(isog);
    i:=Index(nus,nu);
    require i ne 0 : "nu must be a place of the commutative endomorphism algebra above p";
    vprint AdmissibleCMType : "LocalSignAtRamifiedPlace : start";

    // The part of the signs which does not depend on the CM-type, computed once for the whole isogeny
    // class. The precision of the p-adic embeddings is doubled until every residue is determined, as
    // pAdicEmbeddingsData does for the precision of the complex roots.
    if not assigned isog`RamifiedSignData then
        prec:=60;
        repeat
            error if prec gt 2^10*60, "the precision needed by the signs at the ramified places is too large";
            ok,kk,base,rho:=ramified_sign_data(isog,prec);
            vprint AdmissibleCMType : "LocalSignAtRamifiedPlace : precision",prec,ok select "enough" else "too small";
            prec:=2*prec;
        until ok;
        isog`RamifiedSignData:=<kk,base,rho>;
    end if;
    kk,base,rho:=Explode(isog`RamifiedSignData);

    f_nu:=InertiaDegree(nu);
    e_nu:=RamificationIndex(nu);
    q_nu:=p^f_nu;
    n:=AbsoluteDimension(Algebra(ZFVOrder(isog)));
    ks:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI) ];
    // The bridge of the comments at the top of the file applies the formula to the conjugate CM-type. At a
    // place fixed by the CM-involution the embeddings inducing nu are permuted by the conjugation, and PHI
    // contains exactly one embedding of each conjugate pair, so the conjugate of PHI cap Sigma_nu is the
    // complement of PHI cap Sigma_nu in Sigma_nu.
    kbar:=[ k : k in [1..n] | place[k] eq i and not k in ks ];
    assert #kbar eq (e_nu*f_nu) div 2;
    c:=base[i]*&*[ kk | rho[i][k]^(-q_nu) : k in kbar ];
    assert c in {kk!1,kk!-1}; // the whole product must be a sign: a check on the whole computation
    vprint AdmissibleCMType : "LocalSignAtRamifiedPlace : end";
    return c eq kk!1 select 1 else -1;
end intrinsic;

/* TESTS

    printf "### Testing LocalSignAtInertPlace and LocalSignAtRamifiedPlace:";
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
    // because so is the obstruction group X.
    //  x^4+3*x^2+9              : one inert place over F_3
    //  x^4+3*x^3+6*x^2+9*x+9    : two ramified places over F_3
    //  x^4-3*x^2+9              : two ramified places over F_3
    //  x^4+9*x^2+81             : two ramified places over F_9
    //  x^4+3*x^3+18*x^2+27*x+81 : one ramified and one inert place over F_9
    data:=[ <x^4+3*x^2+9,[2,3]>, <x^4+3*x^3+6*x^2+9*x+9,[2,3]>, <x^4-3*x^2+9,[1,4]>,
            <x^4+9*x^2+81,[1,4]>, <x^4+3*x^3+18*x^2+27*x+81,[1,4]> ];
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
    SetAssertions(1);
    printf " all good!";
*/
