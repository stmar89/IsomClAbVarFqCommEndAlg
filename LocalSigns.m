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
// Local signs: the general recipe at a ramified place
/////////////////////////////////////////////////////
// This file computes the local sign c_v(delta) at a place v of E^+ above p which ramifies in E, for every p, by the
// recipe of Section 4.4 of the delta-note: Prop. 4.5(b), and at p=2 the Hilbert symbol. It is the only recipe at
// p=2. At odd p the default is Prop. 4.9 (AdmissibleCMType.m), which is faster, and this recipe is used only with
// the parameter UseGeneralRecipe of LocalSignAtRamifiedPlace and IsAdmissibleCMType. The intrinsics, the verdict
// and the other local signs are in AdmissibleCMType.m.
//
// NOTATION. As at the top of AdmissibleCMType.m:
// - E=Q[pi], A=L(x)E, alpha and delta (the intrinsics return delta^-1), bar the CM-involution;
// - tau is the arithmetic Frobenius, and sigma_hat=tau^-1 is the Frobenius of the delta-note.
// Further:
// - K: the field of the p-adic roots r_1,...,r_n of h fixed by pAdicEmbeddingsData, that is, the splitting field of
//   h over Qp, with invariants e_K, f_K, k_K, maximal unramified subfield K^ur, and a uniformizer varpi_K. Its Galois
//   group G_K and the automorphisms s_g of K, with s_g(r_i)=r_(i^g), are computed by galois_data_K in
//   pAdicEmbeddings.m, which explains how. The embedding phi_k=HomsToC(E)[k] of E maps pi to r_(psi(k)), where psi
//   is the matching of pAdicEmbeddingsData.
// - K_R: the unramified extension of K of degree R, with residue field k_R.
// - nu: a place of E above p with bar(nu)=nu, ramified over v, with invariants e_nu (even), f_nu and q_nu=p^f_nu.
//   Sigma_nu is the set of the embeddings inducing nu; each slot of nu has e_nu of them. The anchor phi_nu=phi_k0 is
//   the first embedding of Sigma_nu in the slot 0. Any of the e_nu embeddings of the slot 0 can be the anchor.
// - F_0=phi_nu(E_nu)*Qp^ur (completed): totally ramified of degree e_nu over Qp^ur. On it acts
//   rho=sigma_hat^(-f_nu)=tau^f_nu, which fixes phi_nu(E_nu). The involution bar acts on F_0 through phi_nu(E_nu)
//   and is trivial on the residues.
// - T(x): the Teichmueller lift of x in a residue field. For a unit y, red(y) is its residue and <y>=y/T(red(y)) its
//   1-unit part, so y=T(red(y))*<y>, both factors multiplicative in y. Every automorphism s satisfies
//   s(T(x))=T(s(x)), hence s(<y>)=<s(y)>, and rho(T(x))=T(x)^q_nu. In K_R, T(red(y)) is the limit of y^(Q^k), Q=#k_R.
// - varpi_nu=phi_nu(t_nu), with t_nu=UniformizersInQFAt_p(isog,[nu])[1]: a uniformizer of phi_nu(E_nu), so rho
//   fixes it, and bar(varpi_nu)=phi_nu(bar(t_nu)).
// - N_p: the number of p-adic digits computed: N_p=3 at p=2 and N_p=2 at odd p (see 6).
//
// THE BRIDGE. As in AdmissibleCMType.m (THE NUMBERING 1)), the formulas are applied to alpha_g=p/tau^-1(bar(alpha))
// and to the CM-type PHI0 itself, which satisfies the Shimura-Taniyama condition for pi, not to its conjugate.
//
// THE RECIPE, for the one CM-type PHI0 returned by shimura_taniyama_type (step 8 gives the others).
// 1) The Galois group: G_K, the Frobenius exponents j(g) and the inertia group I_K, by galois_data_K.
// 2) n0 and D_nu (Def. 4.1, Alternative Step 5(a), and Remark 4.6 with varpi=varpi_K):
//         n0   = prod_(g in I_K) s_g(varpi_K),
//         D_nu = prod_(j<f_nu) prod_g s_g(varpi_K),   over the g with s_g=sigma_hat^j on K^ur and
//                                                      s_g^-1*phi_nu in PHI0.
//    Here s_g^-1*phi_nu is the embedding phi_k with psi(k)=psi(k0)^(g^-1). Since f_nu divides f_K, the j<f_nu are
//    distinct modulo f_K. Asserted:
//    - v_p(n0)=1;
//    - D_nu has f_nu*e_K/2 factors: for each j the g form a coset of I_K, which covers each embedding of the slot j
//      e_K/e_nu times, and PHI0 has e_nu/2 embeddings in each slot of a ramified place. So
//      v(D_nu)=v(A_nu)=f_nu*e_nu/2 in valuations of nu, and B below is a unit;
//    - D_nu lies in F_0: s_g(D_nu)=D_nu for the g in I_K with psi(k0)^g=psi(k0), whose fixed field in K is
//      phi_nu(E_nu)*K^ur=K meet F_0. This checks the cosets and the type before any digit is solved.
// 3) A_nu, delta_1 and B. They are computed in K_R0, with R0=a/gcd(a,f_K), which contains the roots lambda_i of the
//    defining polynomial of L. As in ramified_sign_data (AdmissibleCMType.m):
//         A_nu    = prod_(j<f_nu) p/ev_(j+1)(bar(alpha)),
//         delta_1 = (delta)_0 / phi_nu(t_nu*bar(t_nu))^(d_0/2),
//    with alpha and delta from alpha_delta_at_place at the precision of PRECISION below. Then B=A_nu/D_nu, a unit
//    of F_0.
// 4) The two parts of u. Since B is a unit, eta in Prop. 4.5(b) can be taken to be a unit. Let
//    u=delta_1*eta*bar(eta)/omega_0, the unit of E_v^+ in the proof of Prop. 4.5(b), and gamma_i=(pi-bar(pi))^2 in
//    the component E_i^+ of v, so that c_v(delta)=(u,gamma_i)_v. Then
//         (u,gamma_i)_v = (T(red(u)),gamma_i)_v * (<u>,gamma_i)_v,
//    and one of the two factors is always 1:
//      - p odd: <u> lies in 1+p_v, which consists of squares, so c_v=red(u)^((q_nu-1)/2), the residue formula of
//        Prop. 4.5(b): the residue field of E_v^+ has q_nu elements, since v is ramified in E;
//      - p=2: T(red(u)) is a root of unity of odd order in E_v^+, hence a square, so c_v=(<u>,gamma_i)_v.
//    Both parts split along the factors of u:
//         red(u) = red(delta_1)*red(eta)^2/red(omega_0),      <u> = <delta_1>*<eta>*bar(<eta>)/<omega_0>.
// 5) The residue part, used at odd p only.
//    - eta solves eta=B*sigma_hat^f_nu(eta) (Prop. 4.5(b)), that is, eta=rho(eta') with rho(eta')/eta'=B;
//    - omega_0 solves p*sigma_hat(omega_0)=n0*omega_0 (Thm 4.2(a)), that is, omega_0=tau(omega') with
//      tau(omega')/omega'=p/n0;
//    - on residues: z^(q_nu-1)=red(B) and y^(p-1)=red(p/n0), solved in a finite extension of the residue field, and
//      red(eta)=z^q_nu, red(omega_0)=y^p. Asserted: red(u) lies in F_(q_nu);
//    - another root z or y changes eta by an element of E_nu^*, or omega_0 by one of Qp^*; neither changes the
//      admissible CM-types (Thm 4.2(a), Prop. 4.5). But y must be the same at every place: for f_nu odd another y
//      changes the sign at nu. So y is chosen once, and every field used for z is an extension of the field of y.
// 6) The 1-unit part, modulo p^N_p (at odd p only a check, see 7). At p=2 this is enough: the symbol depends on u
//    only modulo 4*p_v, since 1+4*p_v consists of squares, and 8 lies in 4*p_v. The equations of 5) are solved one
//    digit at a time in K_R; T commutes with rho and tau, so the 1-unit parts satisfy them on their own:
//    - <eta'>, with rho(<eta'>)/<eta'>=<B>:
//         <eta'> = prod_(m=1)^(N_p*e_nu-1) (1+T(t_m)*varpi_nu^m),
//      where t_m^q_nu-t_m=d_m in k_R, and d_m is the residue of (<B>*eta'/rho(eta')-1)/varpi_nu^m, with eta' the
//      product of the previous digits; rho(eta') is the same product with T(t_k)^q_nu for T(t_k), since rho fixes
//      varpi_nu. Then
//         <eta> = rho(<eta'>) = prod (1+T(t_m)^q_nu*varpi_nu^m),   bar(<eta>) = prod (1+T(t_m)^q_nu*bar(varpi_nu)^m),
//      so neither rho nor bar has to be implemented on K_R;
//    - <omega'>, with tau(<omega'>)/<omega'>=<p/n0>, the same way, with uniformizer p and the digits m=1..N_p-1:
//         <omega'> = prod (1+T(s_m)*p^m),   s_m^p-s_m=d_m,   <omega_0> = tau(<omega'>) = prod (1+T(s_m)^p*p^m);
//    - the degree R. Let c be the norm of <B> from phi_nu(E_nu)*W(k_R) to phi_nu(E_nu). The digit m has a solution in
//      k_R iff c=1 modulo varpi_nu^(m+1), and going from R to p*R replaces c by c^p. Modulo p^N_p a solution exists
//      for R=R0*p^j; since v(c^p-1)>=min(p*v(c-1),v(c-1)+e_nu), at p=2 we get R/R0<=8 for e_nu=2 and R/R0<=16 for
//      e_nu=4. R starts at R0 and is multiplied by p until every digit has a solution, at every ramified place and
//      for omega'. All the digits lie in the same K_R, so one omega_0 serves every place, as Prop. 4.5 requires.
// 7) The symbol.
//    - <u> is approximated by u~ in the maximal order of E_i^+: the flat coordinates over Qp of the phi_nu(b), for b
//      in a Z-basis of O_(E_i^+), are combined to agree with those of <u> modulo p^N_p, an integral system with
//      p^N_p*I appended. The flat coordinates are taken with respect to the basis of a tower of unramified and
//      Eisenstein extensions, which is an integral basis of O_(K_R).
//    - Since O_(E^+)(x)Zp maps onto O_(E_v^+), the system has a solution iff <u> lies in
//      phi_nu(O_(E_v^+))+p^N_p*O_(K_R). This is asserted: it checks that <u> lies in E_v^+, and so it tests B,
//      delta_1, omega_0 and the digits together.
//    - u~/<u> lies in 1+p^N_p*O_(E_v^+), which consists of squares, so (<u>,gamma_i)_v=HilbertSymbol(u~,gamma_i,p_v),
//      where p_v is the prime of O_(E_i^+) whose Z-basis phi_nu maps into the maximal ideal.
//    - p=2: c_v(delta) for PHI0 is this symbol. p odd: the symbol is asserted to be 1, and c_v(delta) is the
//      residue sign of 5).
// 8) Other CM-types (Prop. 4.7, which holds at p=2). The sign c_v of a Shimura-Taniyama PHI is the one of PHI0
//    times (-1)^k_v, where k_v is the number of conjugate pairs of Sigma_nu on which PHI and PHI0 differ, that is,
//    the number of embeddings of PHI inducing nu which are not in PHI0. For the other CM-types the local signs are
//    those of a Shimura-Taniyama type that differs only at split places (THE VERDICT 2) in AdmissibleCMType.m), so
//    the same rule applies. Steps 1-7 are done once per isogeny class, and the result, with the constants u of the
//    inert places with e_nu odd computed with the lambda of 3), is cached in the attribute RamifiedSignDataGeneral
//    (general_data in AdmissibleCMType.m).
//
// CHOICES. The following are free and do not change the admissible CM-types:
// - varpi_K (Remark 4.6 and Thm 4.2(b): the class of delta_PHI does not change);
// - theta, and the roots t_m, s_m, z, y (with y the same at every place, see 5));
// - the anchor phi_nu among the e_nu embeddings of the slot 0 (Prop. 4.5 holds for any phi_nu in Sigma_nu, and the
//   slots do not depend on the choice in the slot 0);
// - lambda, the same at every non-split place (Lemma 6 and Cor. 7 of the omega_0 note, whose proofs hold for every
//   p): the constants u of the inert places with e_nu odd are computed with the lambda of 3) (THE CONSTANT u in
//   AdmissibleCMType.m), and stored with the signs;
// - omega_0 itself, which can change by an r in Zp^*: this multiplies delta_PHI by r, and the obstruction vector
//   changes by chi(r,1), which lies in X (Prop. 3.6(c)).
// In particular the signs of this recipe and those of Prop. 4.9 can differ by such a common factor, so only the
// admissible CM-types can be compared, not the signs.
//
// PRECISION.
// - K: the roots at precision prec, doubled by general_data (AdmissibleCMType.m) until every check which depends on
//   it passes; those checks make general_ramified_signs return ok=false: the rank of the theta system, the gap of
//   the theta test and the residues of the s_g(zeta) (galois_data_K), the valuations of the s_g(varpi_K), the
//   valuations read by inert_offsets, the test that D_nu lies in F_0, the precision of a digit and the residual of
//   the digits, the convergence of a Teichmueller lift, and the precision of <u>. The other checks are asserts. At the starting precision 60
//   none of them failed on the 91 classes over F_2 of the tests; from precision 20 the doubling was needed.
// - alpha and delta: m=a+g_nu+2, the precision at which AlphaDualAtConjStablePlaceRhoId computes them from scratch
//   (at a ramified place the involution fixes the places of A above nu, so this intrinsic is used). So the sign
//   reads exactly the stored elements, with no lift. alpha_delta_at_place(isog,nu,m) returns them modulo p^m,
//   so a factor of A_nu or delta_1 of valuation w, in powers of varpi_nu, is known to relative precision e_nu*m-w.
//   The valuations of bar(alpha) are at most g_nu*e_nu/2 and those of delta^-1 at most (g_nu-1)*e_nu, so the
//   relative precision, in powers of p, is at least a+g_nu/2+2>=3.5 for A_nu and a+3>=4 for delta_1, both at least
//   N_p. Every valuation read is checked to be at most e_nu*(m-N_p); if not, m is increased, which lifts the
//   stored elements (this did not happen in the tests).
//
// TESTS of the prototype (2026-12-21) on which this code is based: on 91 classes over F_2, Prop. 4.7 holds exactly
// for every Shimura-Taniyama type, the obstruction vector does not change modulo X with another varpi_K, theta,
// anchor, lambda, precision of K, or N_p+1 digits, nor with alpha and delta lifted to a larger precision; the
// admissible CM-types are among those consistent with the tables of principal polarizations, and equal to them in
// the 75 classes where the latter are a proper subset. At odd p, on 4,702 classes, the admissible CM-types agree
// with those of Prop. 4.9 and the symbol of the 1-unit part is 1.

import "pAdicEmbeddings.m" : galois_data_K, to_Z, as_poly_in_theta, eval_poly_in_theta;
import "AdmissibleCMType.m" : is_inert, alpha_delta_at_place, shimura_taniyama_type, inert_offsets;

declare verbose LocalSigns,2;

/////////////////////////////////////////////////////
// Local functions
/////////////////////////////////////////////////////

teich:=function(L,red,Q,c)
// The Teichmueller lift T(c) of an element c of the residue field of the p-adic field L, where red is the
// reduction map and Q is the size of the residue field: the iteration y:->y^Q fixes T(c), and moves the error of
// any lift further at each step. Returns false if the iteration does not stabilize at the precision of L, and
// true and T(c) otherwise.
    if c eq 0 then
        return true,L!0;
    end if;
    y:=L!(c @@ red);
    for it in [1..500] do
        y0:=y;
        y:=y^Q;
        if IsWeaklyZero(y-y0) then
            return true,y;
        end if;
    end for;
    return false,L!0;
end function;

one_unit_part:=function(L,OL,red,Q,y)
// The 1-unit part <y>=y/T(red(y)) of the unit y of L, and false if the Teichmueller lift did not converge.
    ok,T:=teich(L,red,Q,red(OL!y));
    if not ok then
        return false,L!0;
    end if;
    return true,y/T;
end function;

solve_digits:=function(L,OL,kk,red,vp,C1,q,Nd)
// The digit solver of 6) at the top of the file. Solves rho(x)/x=C1 modulo vp^Nd in L, one digit at a time, where
// C1 is a 1-unit of L, rho fixes vp, and rho acts on the Teichmueller lifts as T:->T^q. The digit m multiplies x by
// 1+T(t)*vp^m, with t^q-t=d and d the residue of (C1*x/rho(x)-1)/vp^m. Returns:
//  - status: "ok"; "nosol" if some digit has no solution in the residue field kk of L, so that L has to be
//    enlarged; "prec" if the precision of L is not enough;
//  - Tq: the sequence of the T(t_m)^q, m=1..Nd-1, so that rho(x)=prod (1+Tq[m]*vp^m).
    Q:=#kk;
    X:=PolynomialRing(kk).1;
    x:=L!1;
    rx:=L!1; // rho(x)
    Tq:=[ L | ];
    for m in [1..Nd-1] do
        xx:=(C1*x/rx-1)/vp^m;
        if AbsolutePrecision(xx) lt 1 then
            return "prec",Tq;
        end if;
        assert Valuation(xx) ge 0;
        d:=red(OL!xx);
        rts:=Roots(X^q-X-d);
        if #rts eq 0 then
            return "nosol",Tq;
        end if;
        ok,T:=teich(L,red,Q,rts[1][1]);
        if not ok then
            return "prec",Tq;
        end if;
        x*:=1+T*vp^m;
        Append(~Tq,T^q); // rho(T(t))=T(t)^q=T(t^q)
        rx*:=1+Tq[m]*vp^m;
    end for;
    // the residual: C1*x/rho(x)=1 modulo vp^Nd. It can fail only because of the precision of L, since each digit
    // removes the next one of the error.
    if Valuation(C1*x/rx-1) lt Nd*Valuation(vp) then
        return "prec",Tq;
    end if;
    return "ok",Tq;
end function;

general_ramified_signs:=function(isog,prec)
// The recipe at the top of the file, with the p-adic roots at precision prec, at every place of E above p which is
// fixed by the CM-involution and ramified over E^+, for the CM-type PHI0 returned by shimura_taniyama_type.
// Returns:
//  - ok: false if the precision prec is not enough (see PRECISION); the other values are then meaningless;
//  - ram: the indices in pAdicEmbeddingsData of the ramified places;
//  - ks0: the indices in HomsToC(E) of the embeddings of PHI0;
//  - signs0: signs0[j] is the sign c_v(delta) of PHI0 at the place ram[j];
//  - off: the constants u of the inert places with e_nu odd, computed with the lambda of 3), as returned by
//    inert_offsets (THE CONSTANT u in AdmissibleCMType.m); empty if there is no ramified place, when no sign of this
//    recipe depends on lambda and the constants of the data of Prop. 4.9 are used instead.
    t_start:=Cputime();
    p:=CharacteristicFiniteField(isog);
    a:=Ilog(p,FiniteField(isog));
    E:=Algebra(ZFVOrder(isog));
    F:=PrimitiveElement(E);
    n:=AbsoluteDimension(E);
    nus,place,slot:=pAdicEmbeddingsData(isog);
    psi:=isog`pAdicEmbeddingsGaloisData[2];
    PHI0:=shimura_taniyama_type(isog);
    ks0:=[ IndexOfHomToC(isog,hh) : hh in Homs(PHI0) ];
    ram:=[ i : i in [1..#nus] | IsConjugateStable(nus[i]) and not is_inert(isog,nus[i]) ];
    if #ram eq 0 then
        return true,ram,ks0,[ Integers() | ],[ Integers() | ];
    end if;
    Np:=p eq 2 select 3 else 2; // the number of p-adic digits, see 6)

    // 1) K and its Galois group
    ok,GD:=galois_data_K(isog,prec);
    if not ok then
        vprint LocalSigns : "general_ramified_signs : the Galois data need a larger precision";
        return false,ram,ks0,[ Integers() | ],[ Integers() | ];
    end if;
    K,r,M,GK,sthK,jg,IK,tol:=Explode(GD);
    deg:=AbsoluteDegree(K);
    fK:=AbsoluteInertiaDegree(K);
    eK:=deg div fK;
    Fvals:=[ K!y : y in pAdicEmbeddingValues(isog,F,prec) ];

    // 2) n0. The images s_g(varpi_K) are the values at s_g(theta) of the polynomial P_(varpi_K).
    varpiK:=UniformizingElement(K);
    Pv:=as_poly_in_theta(K,M,varpiK);
    svK:=[ eval_poly_in_theta(Pv,sthK[l]) : l in [1..deg] ]; // s_g(varpi_K)
    // the s_g(varpi_K) are uniformizers: this can fail only because of the error of the coordinates of P_(varpi_K)
    if not forall{ y : y in svK | Valuation(y) eq 1 } then
        vprint LocalSigns : "general_ramified_signs : the images of varpi_K need a larger precision";
        return false,ram,ks0,[ Integers() | ],[ Integers() | ];
    end if;
    n0:=&*[ svK[l] : l in IK ];
    assert Valuation(n0) eq eK; // v_p(n0)=1

    // 3) K_R0, which contains the roots of the defining polynomial of L, ordered as in ramified_sign_data so that
    // red(lam[i+1])^p=red(lam[i]); lam[1] is the embedding lambda
    L0,_,_,_,_,_,_,Delta_map,_,Adata:=DieudonneAlgebraCommEndAlg(isog);
    _,_,mAW,_:=Explode(Adata); // mAW : A -> L^n, the coordinates in the basis 1,pi_A,...,pi_A^(n-1)
    bar_onA:=BarOnDieudonneAlgebra(isog);
    hL:=DefiningPolynomial(L0);
    R0:=a div GCD(a,fK);
    K1:=R0 gt 1 select UnramifiedExtension(K,R0) else K;
    OK1:=RingOfIntegers(K1);
    kK1,redK1:=ResidueClassField(OK1);
    roots_hL:=a eq 1 select [K1!0] else [ rr[1] : rr in Roots(PolynomialRing(K1)!hL) ];
    assert #roots_hL eq a;
    lam:=[roots_hL[1]];
    for i in [2..a] do
        nxt:=[ y : y in roots_hL | redK1(OK1!y)^p eq redK1(OK1!lam[i-1]) ];
        assert #nxt eq 1;
        Append(~lam,nxt[1]);
    end for;
    // lambda(c) for c in L, as an element of K1 (the constant term apart: Magma evaluates 0^0 to O(1))
    lam_val:=function(cc,l)
        cs:=Eltseq(cc);
        return (K1!cs[1])+&+[ K1 | (K1!cs[k])*l^(k-1) : k in [2..#cs] ];
    end function;
    // the constants u of the inert places with e_nu odd, with this lambda (THE CONSTANT u in AdmissibleCMType.m)
    ok,off:=inert_offsets(isog,K1,lam,Fvals);
    if not ok then
        vprint LocalSigns : "general_ramified_signs : the constants u at the inert places need a larger precision";
        return false,ram,ks0,[ Integers() | ],[ Integers() | ];
    end if;

    // E^+ and gamma=(pi-bar(pi))^2 as an element of E^+, as in ObstructionGroup.m
    Ep,mp:=TotallyRealSubAlgebra(E);
    nfsp:=Components(Ep);
    idE:=OrthogonalIdempotents(E);
    basp:=AbsoluteBasis(Ep);
    Wm:=Matrix(Rationals(),[ AbsoluteCoordinates(mp(b)) : b in basp ]);
    gE:=(F-ComplexConjugate(F))^2;
    yy:=Solution(Wm,Matrix(Rationals(),[ AbsoluteCoordinates(gE) ]));
    gammap:=&+[ yy[1][k]*basp[k] : k in [1..#basp] ];
    assert mp(gammap) eq gE;

    // The data of each ramified place: the unit B and delta_1 of 3), and what 7) needs
    data:=[* *]; // a list: the places can lie in different components of E^+, whose fields differ
    for i in ram do
        nu:=nus[i];
        f_nu:=InertiaDegree(nu);
        e_nu:=RamificationIndex(nu);
        g_nu:=GCD(a,f_nu);
        q_nu:=p^f_nu;
        assert IsEven(e_nu); // E_nu/E_v^+ is ramified quadratic
        // the anchor phi_nu=phi_k0: the first embedding inducing nu in the slot 0
        k0:=[ k : k in [1..n] | place[k] eq i and slot[k] eq 0 ][1];
        rr:=K1!Fvals[k0]; // phi_nu(F)
        // the component ii of an element of A, as in ramified_sign_data
        ev:=function(z,ii)
            cs:=Eltseq(mAW(z));
            l:=lam[(ii mod a)+1];
            return lam_val(cs[1],l)+&+[ K1 | lam_val(cs[k],l)*rr^(k-1) : k in [2..#cs] ];
        end function;
        assert IsWeaklyZero(ev(Delta_map(F),0)-rr); // ev_0 extends phi_nu on E
        t_nu:=UniformizersInQFAt_p(isog,[nu])[1];
        vnu:=K1!(K!pAdicEmbeddingValues(isog,t_nu,prec)[k0]); // varpi_nu
        vnub:=K1!(K!pAdicEmbeddingValues(isog,ComplexConjugate(t_nu),prec)[k0]); // bar(varpi_nu)
        w:=Valuation(vnu); // the valuation in K of an element of valuation 1 at nu
        assert w*e_nu eq eK and Valuation(vnub) eq w;

        // A_nu and delta_1 from alpha and delta at the least precision m>=a+g_nu+2 at which every valuation read is
        // at most e_nu*(m-Np) in powers of varpi_nu, so that the relative precision is at least Np (PRECISION)
        m:=a+g_nu+2;
        while true do
            alpha,delta_inv:=alpha_delta_at_place(isog,nu,m);
            abar:=[ ev(bar_onA(alpha),j+1) : j in [0..f_nu-1] ];
            dinv0:=ev(delta_inv,0);
            if forall{ y : y in abar cat [dinv0] | Valuation(y) le w*e_nu*(m-Np) } then
                break;
            end if;
            m+:=1;
            assert m le a+g_nu+12;
        end while;
        vprintf LocalSigns : "general_ramified_signs : place %o, e_nu=%o, f_nu=%o, alpha and delta at precision %o\n",
                i,e_nu,f_nu,m;
        A_nu:=&*[ p/y : y in abar ];
        assert Valuation(A_nu) eq w*(f_nu*e_nu div 2); // val_nu(A_nu)=e_nu*f_nu/2
        d0_val:=-Valuation(dinv0);
        assert d0_val mod w eq 0;
        d0:=d0_val div w;
        assert IsEven(d0); // (delta)_0 lies in the subfield fixed by the involution (Prop. 4.5(b))
        delta_1:=(1/dinv0)/(vnu*vnub)^(d0 div 2);
        assert Valuation(delta_1) eq 0;

        // s_g^-1*phi_nu=phi_(kofg[l]) for g=GK[l]: psi(k)=psi(k0)^(g^-1). It lies in the slot j(g) of nu.
        kofg:=[];
        for l in [1..deg] do
            ks:=[ k : k in [1..n] | psi[k] eq psi[k0]^(GK[l]^-1) ];
            assert #ks eq 1;
            assert place[ks[1]] eq i and slot[ks[1]] eq jg[l] mod f_nu;
            Append(~kofg,ks[1]);
        end for;
        // D_nu: the g with j(g)<f_nu and s_g^-1*phi_nu in PHI0 (THE BRIDGE)
        ls:=[ l : l in [1..deg] | jg[l] lt f_nu and kofg[l] in ks0 ];
        assert #ls eq f_nu*eK div 2;
        D:=&*[ svK[l] : l in ls ];
        // D_nu lies in F_0: it is fixed by the inertia of phi_nu(E_nu), the g in I_K fixing phi_nu(pi)
        stab:=[ l : l in IK | psi[k0]^GK[l] eq psi[k0] ];
        assert #stab eq eK div e_nu;
        // This is checked through the coordinates of D in theta, which have an error: so if it fails, the precision
        // is reported as too small (it never failed at the default starting precision in the tests).
        PD:=as_poly_in_theta(K,M,D);
        if not forall{ l : l in stab | Valuation(eval_poly_in_theta(PD,sthK[l])-D)-Valuation(D) ge tol } then
            vprint LocalSigns : "general_ramified_signs : the test that D_nu lies in F_0 needs a larger precision";
            return false,ram,ks0,[ Integers() | ],[ Integers() | ];
        end if;
        assert Valuation(D) eq Valuation(A_nu); // B is a unit
        B:=A_nu/(K1!D);

        // for 7): the component E_i^+ of v, gamma_i, a Z-basis of O_(E_i^+), its images under phi_nu, and p_v
        ic:=rep{ j : j in [1..#idE] | not idE[j] in nu };
        Kp:=nfsp[ic];
        OKp:=MaximalOrder(Kp);
        gam:=Kp!Components(gammap)[ic];
        emb:=function(y) // y in Kp :-> phi_nu(y) in K
            z:=Ep![* j eq ic select nfsp[j]!y else nfsp[j]!0 : j in [1..#nfsp] *];
            return K!pAdicEmbeddingValues(isog,mp(z),prec)[k0];
        end function;
        BO:=[ Kp!b : b in Basis(OKp) ];
        phiBO:=[ emb(b) : b in BO ];
        pv:=[ P[1] : P in Decomposition(OKp,p) | forall{ b : b in Basis(P[1]) | Valuation(emb(Kp!b)) gt 0 } ];
        assert #pv eq 1;
        Append(~data,<i,e_nu,f_nu,q_nu,vnu,vnub,B,delta_1,gam,BO,phiBO,pv[1]>);
    end for;

    // 6) The digits, in K_R with R=R0*p^j as small as possible: one field for the whole class, so one omega_0.
    // The problems <C,uniformizer,q,number of digits>: <omega'> first, then <eta'> at every place.
    probs:=[ <K1!(p/n0),K1!p,p,Np> ] cat [ <dt[7],dt[5],dt[4],Np*dt[2]> : dt in data ];
    R:=R0;
    repeat
        L:=R eq R0 select K1 else UnramifiedExtension(K1,R div R0);
        OL:=RingOfIntegers(L);
        kk,red:=ResidueClassField(OL);
        Q:=#kk;
        sols:=[];
        status:="ok";
        for pr in probs do
            okt,C1:=one_unit_part(L,OL,red,Q,L!pr[1]);
            if not okt then
                status:="prec";
                break;
            end if;
            status,Tq:=solve_digits(L,OL,kk,red,L!pr[2],C1,pr[3],pr[4]);
            if status ne "ok" then
                break;
            end if;
            Append(~sols,Tq);
        end for;
        if status eq "prec" then
            vprint LocalSigns : "general_ramified_signs : the digits need a larger precision";
            return false,ram,ks0,[ Integers() | ],[ Integers() | ];
        elif status eq "nosol" then
            R*:=p;
            assert R le R0*p^6; // R/R0 is at most 16 at p=2, see 6)
        end if;
    until status eq "ok";
    // <omega_0>=tau(<omega'>)=prod (1+T(s_m)^p*p^m)
    om:=&*[ L | 1+sols[1][mm]*p^mm : mm in [1..Np-1] ];
    vp:=Valuation(L!p); // = e_K
    // the residue of omega_0, at odd p only: y^(p-1)=red(p/n0), red(omega_0)=y^p. The root y is chosen ONCE, in
    // kky, and every field used below is an extension of kky (see 5)).
    if IsOdd(p) then
        Xk:=PolynomialRing(kk).1;
        rn:=red(OL!(L!(K1!(p/n0))));
        dy:=Min([ Degree(fa[1]) : fa in Factorization(Xk^(p-1)-rn) ]);
        kky:=dy eq 1 select kk else ext< kk | dy >;
        y:=Roots(PolynomialRing(kky).1^(p-1)-(kky!rn))[1][1];
    end if;

    // 7) The symbols
    signs0:=[ Integers() | ];
    for idt in [1..#data] do
        i,e_nu,f_nu,q_nu,vnu,vnub,B,delta_1,gam,BO,phiBO,pv:=Explode(data[idt]);
        Tq:=sols[idt+1];
        B:=L!B;
        delta_1:=L!delta_1;
        eta:=&*[ L | 1+Tq[mm]*(L!vnu)^mm : mm in [1..#Tq] ];    // <eta>=rho(<eta'>)
        etab:=&*[ L | 1+Tq[mm]*(L!vnub)^mm : mm in [1..#Tq] ];  // bar(<eta>)
        okt,d1:=one_unit_part(L,OL,red,Q,delta_1);
        if not okt then
            return false,ram,ks0,[ Integers() | ],[ Integers() | ];
        end if;
        U:=d1*eta*etab/om;                                       // <u>
        // <u> must be known modulo p^Np
        if AbsolutePrecision(U) lt Np*vp then
            vprint LocalSigns : "general_ramified_signs : <u> needs a larger precision";
            return false,ram,ks0,[ Integers() | ],[ Integers() | ];
        end if;
        assert Valuation(U-1) gt 0;
        Mb:=VerticalJoin(Matrix(Integers(),[ to_Z(L!(K1!z)) : z in phiBO ]),
                         p^Np*IdentityMatrix(Integers(),AbsoluteDegree(L)));
        okc,sol:=IsConsistent(Mb,Vector(Integers(),to_Z(U)));
        assert okc; // <u> lies in phi_nu(O_(E_v^+))+p^Np*O_(K_R)
        ut:=&+[ sol[j]*BO[j] : j in [1..#BO] ];
        hs:=HilbertSymbol(ut,gam,pv);
        if p eq 2 then
            Append(~signs0,hs);
        else
            assert hs eq 1; // at odd p the 1-unit part is a square
            // the residue part of 5): z^(q_nu-1)=red(B), red(eta)=z^q_nu, red(u)=red(delta_1)*red(eta)^2/y^p
            rb:=red(OL!B);
            dz:=Min([ Degree(fa[1]) : fa in Factorization(Xk^(q_nu-1)-rb) ]);
            d2:=LCM(dy,dz) div dy;
            kk2:=d2 eq 1 select kky else ext< kky | d2 >;
            X2:=PolynomialRing(kk2).1;
            z:=Roots(X2^(q_nu-1)-(kk2!rb))[1][1];
            ru:=(kk2!red(OL!delta_1))*z^(2*q_nu)/(kk2!y)^p;
            assert ru^q_nu eq ru; // red(u) lies in F_(q_nu)
            sres:=ru^((q_nu-1) div 2);
            assert sres in {kk2!1,kk2!(-1)};
            Append(~signs0,sres eq 1 select 1 else -1);
        end if;
    end for;
    vprintf LocalSigns : "general_ramified_signs : K=(%o,%o,%o), R0=%o, R=%o, [K_R:Qp]=%o, prec=%o, time %.2o\n",
            deg,eK,fK,R0,R,AbsoluteDegree(L),prec,Cputime(t_start);
    return true,ram,ks0,signs0,off;
end function;

/* TESTS

    printf "### Testing LocalSigns (the general recipe at a ramified place):";
    //AttachSpec("depends.spec"); AttachSpec("spec");
    SetAssertions(2);
    PP<x>:=PolynomialRing(Integers());
    // p=2, where the general recipe is the only one. For each Weil polynomial, the admissible CM-types, as indices
    // in AllCMTypes, which are the CM-types consistent with the numbers of principal polarizations in the tables
    // of isogeny classes (these sets are proper subsets of all the CM-types, so the test is not vacuous):
    //  x^4+4 over F_2                       : two ramified places, e_nu=2;
    //  x^6-4*x^5+8*x^4-12*x^3+16*x^2-16*x+8 : one ramified and one inert place;
    //  x^6-x^5+2*x^4+4*x^2-4*x+8            : two ramified places and split places, X of dimension 2 in F_2^3;
    //  x^4+64 over F_8                      : a=3, so L is not Q and the field K_R0 is a proper extension of K;
    //  x^4+16 over F_4                      : e_nu=4. Only a regression value: the tables allow all 4 CM-types;
    //  x^8-3*x^7+4*x^6-2*x^5-4*x^3+16*x^2-24*x+16 :
    //      abelian fourfolds, E=E_1 x E_2 and X spanned by (1,1); E_1 has one ramified place with e_nu=2, f_nu=1,
    //      E_2 a pair of split places of degree 1 and one ramified place with e_nu=2, f_nu=2. A regression test for
    //      THE BRIDGE: with the conjugate CM-type, as before 2026-12-23, the recipe gives the 8 other CM-types. The
    //      expected ones are those for which the numbers of principal polarizations are at least the numbers of
    //      Jacobians in the tables.
    data:=[ <x^4+4,[2,3]>, <x^6-4*x^5+8*x^4-12*x^3+16*x^2-16*x+8,[2,3,6,7]>, <x^6-x^5+2*x^4+4*x^2-4*x+8,[2,4,5,7]>,
            <x^4+64,[2,3]>, <x^4+16,[1,4]>,
            <x^8-3*x^7+4*x^6-2*x^5-4*x^3+16*x^2-24*x+16,[1,4,6,7,10,11,13,16]> ];
    for d in data do
        isog:=IsogenyClass(d[1]);
        PHIs:=AllCMTypes(isog);
        adm:=AllAdmissibleCMTypes(isog);
        assert [ i : i in [1..#PHIs] | exists{ PH : PH in adm | PH eq PHIs[i] } ] eq d[2];
        // the predicate, which computes the signs of each CM-type, agrees with the list
        assert [ i : i in [1..#PHIs] | IsAdmissibleCMType(isog,PHIs[i]) ] eq d[2];
        PHI:=AdmissibleCMType(isog);
        assert IsAdmissibleCMType(isog,PHI) and IsShimuraTaniyama(isog,PHI);
        printf ".";
    end for;
    // Odd p: the general recipe gives the same admissible CM-types as Prop. 4.9. The signs themselves can differ by
    // a common factor (see CHOICES at the top of the file), so only the verdicts are compared. The classes are the
    // ones of the tests of AdmissibleCMType.m which have a ramified place; the expected lists are the ones there.
    // The last class, of abelian fourfolds over F_9, has E a field, X=0, one ramified place with e_nu=2, f_nu=2 and
    // one inert place with e_nu=1: the inert sign depends on the numbering of the components, which must be the one
    // of the lambda of the ramified place, and the two recipes choose their lambda separately (THE CONSTANT u in
    // AdmissibleCMType.m). A regression value.
    data:=[ <x^4+3*x^3+6*x^2+9*x+9,[2,3]>, <x^4-3*x^2+9,[1,4]>, <x^4+9*x^2+81,[1,4]>,
            <x^4+3*x^3+18*x^2+27*x+81,[1,2,3,4]>, <x^6+343,[1,4,5,8]>,
            <x^8-4*x^7+6*x^6-6*x^5+9*x^4-18*x^3+54*x^2-108*x+81,[1,4,6,7,10,11,13,16]>,
            <x^8-x^7+6*x^6+9*x^5-27*x^4+81*x^3+486*x^2-729*x+6561,[2,3,5,8,9,12,14,15]> ];
    for d in data do
        isog:=IsogenyClass(d[1]);
        PHIs:=AllCMTypes(isog);
        assert [ i : i in [1..#PHIs] | IsAdmissibleCMType(isog,PHIs[i] : UseGeneralRecipe:=true) ] eq d[2];
        assert [ i : i in [1..#PHIs] | IsAdmissibleCMType(isog,PHIs[i]) ] eq d[2];
        printf ".";
    end for;
    SetAssertions(1);
    printf " all good!";
*/
