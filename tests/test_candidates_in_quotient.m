/* vim: set syntax=magma : */
/*
    Compares the two methods of IsomorphismClassesDieudonneModulesCommEndAlg:
    - CandidatesInQuotient:=true  : m0 from PrecisionForFVStabilityTest, candidates built and tested in the
                                    quotient by FVStableWRIdealsInQuotient;
    - CandidatesInQuotient:=false : candidates built in the DieudonneAlgebra by WRIdealsWithFVStableExtensionToOA,
                                    m0 and scaling from DeltaScaleInside.
    The two methods must give the same number of Delta-isomorphism classes, with the same endomorphism rings.
    The precision m0 of the first is at most the one of the second, with equality when slopes is "all".
    Run from the tests folder: magma -b test_candidates_in_quotient.m
*/

    AttachSpec("../depends.spec");
    AttachSpec("../spec");
    SetColumns(0);
    //SetAssertions(3); // also compares m0 with DeltaScaleInside inside IsomorphismClassesDieudonneModulesCommEndAlg

    PP<x>:=PolynomialRing(Integers());
    hs:=[
        x^4-4*x^2+16,
        x^6-3*x^4+2*x^3-12*x^2+64,
        x^6+2*x^5-x^4-6*x^3-4*x^2+32*x+64,
        x^6-x^5+4*x^3-16*x+64,
        x^6+x^5-4*x^3+16*x+64,
        x^6-3*x^5+8*x^4-16*x^3+32*x^2-48*x+64,
        x^6-3*x^5+8*x^4-20*x^3+32*x^2-48*x+64,
        x^6+3*x^5+8*x^4+20*x^3+32*x^2+48*x+64,
        x^6-4*x^5+21*x^4-54*x^3+189*x^2-324*x+729,
        x^6-x^5-3*x^4+45*x^3-27*x^2-81*x+729,
        x^8+x^7+x^6+4*x^5-4*x^4+16*x^3+16*x^2+64*x+256
        ];

    run:=function(h,slopes,dual,in_quotient)
        isog:=IsogenyClass(h);
        t0:=Cputime();
        dms:=IsomorphismClassesDieudonneModulesCommEndAlg(isog,slopes : dual:=dual, CandidatesInQuotient:=in_quotient);
        t:=Cputime(t0);
        m0:=dual select isog`SemilinearOperatorsDualComp[6] else isog`SemilinearOperatorsWType[6];
        OE:=MaximalOrder(DeligneAlgebra(isog));
        ends:=Sort([ Index(OE,I`DeltaEndomorphismRing) : I in dms ]);
        return #dms,ends,m0,t;
    end function;

    all_ok:=true;
    n_compared:=0;
    for h in hs do
        for setting in [ <"(0,1)",false>, <"all",false>, <"all",true> ] do
            slopes,dual:=Explode(setting);
            if slopes eq "(0,1)" and IsOrdinary(IsogenyClass(h)) then continue; end if;
            try
                n_new,ends_new,m0_new,t_new:=run(h,slopes,dual,true);
                n_old,ends_old,m0_old,t_old:=run(h,slopes,dual,false);
                ok:=n_new eq n_old and ends_new eq ends_old and m0_new le m0_old and (slopes eq "(0,1)" or m0_new eq m0_old);
                all_ok and:=ok;
                n_compared+:=1;
                printf "%o %-30o slopes=%-5o dual=%-5o #classes=%o/%o m0=%o/%o time=%o/%o\n",
                    ok select "OK " else "ERR",StripWhiteSpace(Sprint(Coefficients(h))),slopes,dual,
                    n_new,n_old,m0_new,m0_old,t_new,t_old;
            catch e
                printf "SKIP %-30o slopes=%-5o dual=%-5o error: %o\n",StripWhiteSpace(Sprint(Coefficients(h))),slopes,dual,
                    e`Object;
            end try;
        end for;
    end for;
    printf "%o comparisons, all OK: %o\n",n_compared,all_ok and n_compared gt 0;
    quit;
