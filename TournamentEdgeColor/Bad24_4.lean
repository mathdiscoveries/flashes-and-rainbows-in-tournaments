/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.MaxLeanCore

@[expose] public section
namespace TournamentEdgeColor.MaxLean

theorem bad24_144 : ¬ PathGood 2 4 (codeToTourney 8 16777248) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 16777248 c
  have hm9833 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9911 : R.eq 24 27 = false := hm2_of hnomono 3 7 6 rfl
  have hm9939 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9975 : R.eq 9 24 = false := hm2_of hnomono 4 3 7 rfl
  have hm10015 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9841 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9981 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10019 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9843 : R.eq 24 26 = false := hm2_of hnomono 3 7 5 rfl
  have hm9931 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9961 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm9859 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9974 : R.eq 5 24 = false := hm2_of hnomono 2 3 7 rfl
  have hm9846 : R.eq 13 24 = false := hm2_of hnomono 5 3 7 rfl
  have hm9858 : R.eq 24 25 = false := hm2_of hnomono 3 7 4 rfl
  have hm9927 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9894 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm10025 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9908 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9863 : R.eq 18 24 = false := hm2_of hnomono 6 3 7 rfl
  have hm9963 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10005 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9861 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9882 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9909 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9955 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm10001 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm10004 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9952 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9887 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9862 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9984 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10009 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9879 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9870 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9880 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9837 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9928 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm9944 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9978 : R.eq 23 24 = false := R.symmF (hm2_of hnomono 3 7 2 rfl)
  have hm10006 : R.eq 5 23 = false := R.symmF (hm2_of hnomono 7 2 3 rfl)
  have hm10016 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10034 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9945 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10023 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9883 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9935 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm9965 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hr9982 : R.eq 24 27 = false → R.eq 24 20 = false → R.eq 24 14 = false → R.eq 27 20 = false → R.eq 27 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 3 7 6 5 4 rfl
  have hr9949 : R.eq 9 24 = false → R.eq 9 27 = false → R.eq 9 20 = false → R.eq 24 27 = false → R.eq 24 20 = false → R.eq 27 20 = false → False := hr4_of hnorain 4 3 7 6 5 rfl
  have hr9857 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr9868 : R.eq 24 26 = false → R.eq 24 12 = false → R.eq 24 1 = false → R.eq 26 12 = false → R.eq 26 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 3 7 5 2 0 rfl
  have hr9888 : R.eq 5 24 = false → R.eq 5 26 = false → R.eq 5 11 = false → R.eq 24 26 = false → R.eq 24 11 = false → R.eq 26 11 = false → False := hr4_of hnorain 2 3 7 5 1 rfl
  have hr9890 : R.eq 9 24 = false → R.eq 9 26 = false → R.eq 9 11 = false → R.eq 24 26 = false → R.eq 24 11 = false → R.eq 26 11 = false → False := hr4_of hnorain 4 3 7 5 1 rfl
  have hr9899 : R.eq 13 24 = false → R.eq 13 25 = false → R.eq 13 8 = false → R.eq 24 25 = false → R.eq 24 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 5 3 7 4 2 rfl
  have hr9901 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 24 = false → R.eq 12 5 = false → R.eq 12 24 = false → R.eq 5 24 = false → False := hr4_of hnorain 6 5 2 3 7 rfl
  have hr9906 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr9990 : R.eq 12 5 = false → R.eq 12 24 = false → R.eq 12 27 = false → R.eq 5 24 = false → R.eq 5 27 = false → R.eq 24 27 = false → False := hr4_of hnorain 5 2 3 7 6 rfl
  have hr9913 : R.eq 18 24 = false → R.eq 18 25 = false → R.eq 18 8 = false → R.eq 24 25 = false → R.eq 24 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 6 3 7 4 2 rfl
  have hr9915 : R.eq 24 25 = false → R.eq 24 7 = false → R.eq 24 0 = false → R.eq 25 7 = false → R.eq 25 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 3 7 4 1 0 rfl
  have hr9873 : R.eq 5 24 = false → R.eq 5 27 = false → R.eq 5 20 = false → R.eq 24 27 = false → R.eq 24 20 = false → R.eq 27 20 = false → False := hr4_of hnorain 2 3 7 6 5 rfl
  have hr9933 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr9943 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 7 6 4 2 3 rfl
  have hr9947 : R.eq 18 24 = false → R.eq 18 26 = false → R.eq 18 12 = false → R.eq 24 26 = false → R.eq 24 12 = false → R.eq 26 12 = false → False := hr4_of hnorain 6 3 7 5 2 rfl
  have hr9950 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr9956 : R.eq 14 8 = false → R.eq 14 5 = false → R.eq 14 24 = false → R.eq 8 5 = false → R.eq 8 24 = false → R.eq 5 24 = false → False := hr4_of hnorain 5 4 2 3 7 rfl
  have hr9958 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 4 = false → R.eq 19 9 = false → R.eq 19 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 7 6 4 3 1 rfl
  have hr9959 : R.eq 8 5 = false → R.eq 8 24 = false → R.eq 8 27 = false → R.eq 5 24 = false → R.eq 5 27 = false → R.eq 24 27 = false → False := hr4_of hnorain 4 2 3 7 6 rfl
  have hr9972 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9977 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr9994 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr9996 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 5 2 3 1 rfl
  have hr9998 : R.eq 24 25 = false → R.eq 24 8 = false → R.eq 24 2 = false → R.eq 25 8 = false → R.eq 25 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 3 7 4 2 1 rfl
  have hr10007 : R.eq 18 24 = false → R.eq 18 26 = false → R.eq 18 11 = false → R.eq 24 26 = false → R.eq 24 11 = false → R.eq 26 11 = false → False := hr4_of hnorain 6 3 7 5 1 rfl
  have hr10026 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 6 4 2 0 rfl
  have hr10031 : R.eq 5 24 = false → R.eq 5 26 = false → R.eq 5 14 = false → R.eq 24 26 = false → R.eq 24 14 = false → R.eq 26 14 = false → False := hr4_of hnorain 2 3 7 5 4 rfl
  have hr9834 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have hr9884 : R.eq 24 23 = false → R.eq 24 2 = false → R.eq 24 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 3 7 2 1 0 rfl
  have hr9839 : R.eq 13 24 = false → R.eq 13 25 = false → R.eq 13 7 = false → R.eq 24 25 = false → R.eq 24 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 5 3 7 4 1 rfl
  have hr9953 : R.eq 26 12 = false → R.eq 26 5 = false → R.eq 26 3 = false → R.eq 12 5 = false → R.eq 12 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 7 5 2 3 0 rfl
  have hr9836 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 4 3 1 0 rfl
  have c10037 : R.eq 9 20 = false → R.eq 14 24 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9911; let u2 := hm9939; let u3 := hm9975; let u4 := hm10015; let u5 := R.symm 27 14 (r4_4 hr9982 u1 (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF u4)); let u6 := R.transF1 (R.symm 14 27 u5) u0; hr9949 u3 u6 a0 u1 (R.symmF a2) (R.symmF u2)
  have c10040 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9841; let u1 := hm9981; let u2 := hm10019; hr9857 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10045 : R.eq 1 24 = false → R.eq 1 26 = false → R.eq 12 24 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9931; let u2 := hm9961; hr9868 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10054 : R.eq 5 11 = false → R.eq 11 24 = false → R.eq 5 26 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9859; let u2 := hm9974; hr9888 u2 a2 a0 u0 (R.symmF a1) (R.symmF u1)
  have c10056 : R.eq 9 11 = false → R.eq 11 24 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9859; let u2 := hm9975; hr9890 u2 a2 a0 u0 (R.symmF a1) (R.symmF u1)
  have c10062 : R.eq 8 13 = false → R.eq 8 24 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9858; let u2 := hm9927; hr9899 u0 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u2)
  have c10064 : R.eq 5 20 = false → R.eq 12 24 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9894; let u1 := hm9974; let u2 := hm10025; hr9901 (R.symmF u0) (R.symmF a0) a2 (R.symmF u2) a1 u1
  have c10069 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9841; let u2 := hm9908; hr9906 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10071 : R.eq 12 24 = false → R.eq 12 27 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9939; let u2 := hm9974; let u3 := hm10025; let u4 := of_f (fun u_h => c10064 u_h a0 a2); let u5 := r4_4 hr9990 (R.symmF u3) a0 a1 u2 u0; R.transC (R.symm 5 20 u4) u5 u1
  have c10072 : R.eq 8 18 = false → R.eq 8 24 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9863; let u2 := hm9927; hr9913 u1 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u2)
  have c10074 : R.eq 0 24 = false → R.eq 0 25 = false → R.eq 7 24 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9963; let u2 := hm10005; hr9915 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10079 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9894; let u1 := hm9911; let u2 := hm9939; let u3 := hm9974; let u4 := hm10025; let u5 := R.symm 24 20 (r4_4 hr9873 u3 a1 a0 u1 (R.symmF u2)); let u6 := R.transF1 (R.symm 20 24 u5) u0; hr9990 (R.symmF u4) u6 a2 u3 a1 u1
  have c10082 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9861; let u1 := hm9882; let u2 := hm9909; hr9933 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10087 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9861; let u1 := hm9909; let u2 := hm9955; hr9943 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10089 : R.eq 12 18 = false → R.eq 12 24 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9863; let u2 := hm9961; hr9947 u1 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u2)
  have c10092 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm10001; let u2 := hm10015; hr9950 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10095 : R.eq 5 14 = false → R.eq 8 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9955; let u1 := hm9974; let u2 := hm10004; hr9956 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c10097 : R.eq 4 19 = false → R.eq 4 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9908; let u1 := hm9909; let u2 := hm9952; hr9958 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10098 : R.eq 5 27 = false → R.eq 8 24 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9955; let u2 := hm9974; hr9959 (R.symmF u1) a1 a2 u2 a0 u0
  have c10108 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9887; let u1 := hm9909; let u2 := hm9963; hr9972 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10111 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9955; let u1 := hm10004; let u2 := hm10015; hr9977 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10114 : R.eq 14 24 = false → R.eq 20 24 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9939; let u2 := hm10015; hr9982 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c10124 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9984; let u2 := hm10009; hr9994 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10126 : R.eq 4 12 = false → R.eq 4 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm9879; let u1 := hm9894; let u2 := hm10025; hr9996 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10128 : R.eq 2 24 = false → R.eq 2 25 = false → R.eq 8 24 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9882; let u2 := hm9927; hr9998 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10132 : R.eq 11 18 = false → R.eq 11 24 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9859; let u2 := hm9863; hr10007 u2 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u1)
  have c10143 : R.eq 1 19 = false → R.eq 1 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9861; let u1 := hm9870; let u2 := hm9909; hr10026 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10147 : R.eq 5 14 = false → R.eq 5 26 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9880; let u2 := hm9974; hr10031 u2 a1 a0 u0 (R.symmF a2) (R.symmF u1)
  have c10153 : R.eq 20 24 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9837; let u1 := hm9841; let u2 := hm9879; let u3 := hm9880; let u4 := hm9882; let u5 := hm9911; let u6 := hm9928; let u7 := hm9939; let u8 := hm9944; let u9 := hm9961; let u10 := hm9974; let u11 := hm9978; let u12 := hm9984; let u13 := hm10004; let u14 := hm10006; let u15 := hm10015; let u16 := hm10016; let u17 := hm10025; let u18 := hm10034; let u19 := R.transF1 (R.symm 20 24 a0) u15; let u20 := R.transF1 (R.symm 20 24 a0) u8; let u21 := R.transF1 a0 u10; let u22 := R.transF1 (R.symm 26 27 a1) u9; let u23 := of_f (fun u_h => c10079 u21 u_h u22); let u24 := R.transF1 (R.symm 5 27 u23) u2; let u25 := R.transF1 (R.symm 5 27 u23) (R.symmF u14); let u26 := R.transF1 a1 u16; let u27 := R.trans 5 27 26 u23 (R.symm 26 27 a1); let u28 := R.transF2 (R.symm 5 26 u27) (R.symmF u3); let u29 := of_f (fun u_h => c10095 u28 u_h u19); let u30 := of_f (fun u_h => c10132 u_h u20 u26); let u31 := R.transF1 (R.symm 8 24 u29) u4; let u32 := R.transF1 (R.symm 11 18 u30) u18; let u33 := R.symm 27 0 (r4_2 hr9834 (R.symmF u16) (R.symmF u24) (R.symmF u0) (R.symmF u32) (R.symmF u1)); let u34 := R.transF2 (R.symm 0 27 u33) (R.symmF u25); let u35 := R.transF2 (R.symm 0 27 u33) (R.symmF u5); hr9884 (R.symmF u11) (R.symmF u31) (R.symmF u35) (R.symmF u6) (R.symmF u34) (R.symmF u12)
  have c10154 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9837; let u1 := hm9841; let u2 := hm9846; let u3 := hm9863; let u4 := hm9879; let u5 := hm9880; let u6 := hm9911; let u7 := hm9939; let u8 := hm9945; let u9 := hm9961; let u10 := hm9963; let u11 := hm9974; let u12 := hm9981; let u13 := hm9984; let u14 := hm10004; let u15 := hm10005; let u16 := hm10015; let u17 := hm10016; let u18 := hm10019; let u19 := hm10023; let u20 := of_t (fun u_h => c10153 u_h a0); let u21 := R.transF1 (R.symm 26 27 a0) u5; let u22 := of_f (fun u_h => c10114 u_h u20 u21); let u23 := R.transF1 (R.symm 14 24 u22) u19; let u24 := R.transF1 (R.symm 14 24 u22) u14; let u25 := R.transF1 (R.symm 26 27 a0) u9; let u26 := of_f (fun u_h => c10071 u_h u25 u20); let u27 := R.transF1 (R.symm 12 24 u26) u8; let u28 := of_f (fun u_h => c10128 u27 u_h u24); let u29 := R.transF1 (R.symm 2 25 u28) u13; let u30 := of_f (fun u_h => c10074 u_h u29 u23); let u31 := R.transF2 (R.symm 0 24 u30) u6; let u32 := R.transF2 (R.symm 0 24 u30) (R.symmF u20); let u33 := R.transF2 (R.symm 0 24 u30) (R.symmF u3); let u34 := R.transF2 (R.symm 0 24 u30) (R.symmF u2); let u35 := R.symm 27 4 (r4_1 hr9834 (R.symmF u17) (R.symmF u31) (R.symmF u0) (R.symmF u33) (R.symmF u1)); let u36 := of_f (fun u_h => c10040 u34 u32 u_h); let u37 := R.transF1 (R.symm 4 27 u35) (R.symmF u4); let u38 := R.transF1 (R.symm 4 20 u36) (R.symmF u4); hr9873 u11 u37 u38 u6 (R.symmF u20) (R.symmF u7)
  have c10155 : R.eq 12 24 = true → R.eq 14 24 = true → False := fun a0 a1 => let u0 := hm9837; let u1 := hm9841; let u2 := hm9846; let u3 := hm9863; let u4 := hm9879; let u5 := hm9894; let u6 := hm9911; let u7 := hm9939; let u8 := hm9945; let u9 := hm9963; let u10 := hm9974; let u11 := hm9981; let u12 := hm9984; let u13 := hm10004; let u14 := hm10005; let u15 := hm10016; let u16 := hm10019; let u17 := hm10023; let u18 := R.transF1 (R.symm 12 24 a0) (R.symmF u5); let u19 := R.transF1 (R.symm 12 24 a0) u8; let u20 := R.transF1 (R.symm 14 24 a1) u17; let u21 := R.transF1 (R.symm 14 24 a1) u13; let u22 := of_f (fun u_h => c10128 u19 u_h u21); let u23 := R.transF1 (R.symm 2 25 u22) u12; let u24 := of_f (fun u_h => c10074 u_h u23 u20); let u25 := R.transF2 (R.symm 0 24 u24) u6; let u26 := R.transF2 (R.symm 0 24 u24) (R.symmF u18); let u27 := R.transF2 (R.symm 0 24 u24) (R.symmF u3); let u28 := R.transF2 (R.symm 0 24 u24) (R.symmF u2); let u29 := of_f (fun u_h => c10040 u28 u26 u_h); let u30 := R.transF1 (R.symm 4 20 u29) (R.symmF u4); let u31 := r4_1 hr9873 u10 u30 u6 (R.symmF u18) (R.symmF u7); let u32 := R.transF1 (R.symm 5 27 u31) u4; hr9834 (R.symmF u15) (R.symmF u32) (R.symmF u25) (R.symmF u0) (R.symmF u27) (R.symmF u1)
  have c10156 : R.eq 14 24 = true → R.eq 20 24 = false → False := fun a0 a1 => let u0 := hm9846; let u1 := hm9858; let u2 := hm9879; let u3 := hm9883; let u4 := hm9911; let u5 := hm9927; let u6 := hm9935; let u7 := hm9939; let u8 := hm9945; let u9 := hm9961; let u10 := hm9963; let u11 := hm9974; let u12 := hm9981; let u13 := hm10004; let u14 := hm10005; let u15 := hm10009; let u16 := hm10016; let u17 := hm10019; let u18 := hm10023; let u19 := hm10025; let u20 := of_t (fun u_h => c10155 u_h a0); let u21 := of_f (fun u_h => c10064 u_h u20 a1); let u22 := R.transF2 (R.symm 5 20 u21) u7; let u23 := R.transF1 (R.symm 14 24 a0) u18; let u24 := R.transF1 (R.symm 14 24 a0) u13; let u25 := of_f (fun u_h => c10071 u20 u_h a1); let u26 := R.transF1 (R.symm 12 27 u25) u8; let u27 := R.transF1 (R.symm 5 20 u21) (R.symmF u6); let u28 := R.transF1 (R.symm 5 20 u21) u2; let u29 := of_f (fun u_h => c10098 u22 u24 u_h); let u30 := R.transF2 (R.symm 12 27 u25) (R.symmF u16); let u31 := R.transF2 (R.symm 8 27 u29) (R.symmF u16); let u32 := of_f (fun u_h => c10089 u30 u20 u_h); let u33 := of_f (fun u_h => c10072 u31 u24 u_h); let u34 := R.transF1 u32 u3; let u35 := R.transF1 (R.symm 18 25 u33) u34; let u36 := of_f (fun u_h => c10062 u_h u24 u35); let u37 := R.symm 13 7 (r4_2 hr9839 u0 u35 u1 (R.symmF u23) (R.symmF u14)); let u38 := R.trans 13 8 27 (R.symm 8 13 u36) u29; let u39 := R.transF1 (R.symm 7 13 u37) u10; let u40 := of_f (fun u_h => c10040 u39 u_h u28); let u41 := R.transF1 (R.symm 13 27 u38) u39; let u42 := R.transF2 (R.symm 0 20 u40) (R.symmF u27); c10124 u42 u41 u26
  have c10157 : R.eq 5 27 = false → R.eq 20 24 = false → False := fun a0 a1 => let u0 := hm9911; let u1 := hm9939; let u2 := hm9952; let u3 := hm9955; let u4 := hm9974; let u5 := hm9975; let u6 := hm10004; let u7 := hm10015; let u8 := of_t (fun u_h => c10156 u_h a1); let u9 := of_f (fun u_h => c10114 u8 a1 u_h); let u10 := of_f (fun u_h => c10037 u_h u8 a1); let u11 := r4_2 hr9873 u4 a0 u0 (R.symmF a1) (R.symmF u1); let u12 := R.transF1 (R.symm 14 27 u9) u6; let u13 := of_f (fun u_h => c10087 u_h a0 u12); let u14 := R.transF1 (R.symm 9 20 u10) (R.symmF u2); R.transC (R.symm 5 19 u13) u11 u14
  have c10158 : R.eq 14 24 = false → R.eq 20 24 = false → False := fun a0 a1 => let u0 := hm9833; let u1 := hm9841; let u2 := hm9879; let u3 := hm9908; let u4 := hm9928; let u5 := hm9939; let u6 := hm9945; let u7 := hm9974; let u8 := hm9975; let u9 := hm9978; let u10 := hm9984; let u11 := hm10006; let u12 := hm10015; let u13 := hm10023; let u14 := hm10025; let u15 := of_f (fun u_h => c10114 a0 a1 u_h); let u16 := of_f (fun u_h => c10037 u_h a0 a1); let u17 := of_f (fun u_h => c10157 u_h a1); let u18 := R.transF1 (R.symm 14 27 u15) u0; let u19 := R.transF1 (R.symm 14 27 u15) u13; let u20 := R.transF1 (R.symm 9 20 u16) u3; let u21 := R.transF2 (R.symm 5 27 u17) (R.symmF u5); let u22 := R.transF1 (R.symm 5 27 u17) u2; let u23 := R.transF1 (R.symm 5 27 u17) (R.symmF u11); let u24 := of_f (fun u_h => c10126 u_h u20 u21); let u25 := of_f (fun u_h => c10064 u21 u_h a1); let u26 := of_f (fun u_h => c10097 u_h u22 u18); let u27 := R.transF1 (R.symm 4 12 u24) u1; let u28 := R.transF1 (R.symm 12 24 u25) u27; let u29 := R.transF1 (R.symm 12 24 u25) u6; let u30 := R.transF1 (R.symm 4 19 u26) u1; let u31 := R.symm 23 0 (r4_4 hr9884 (R.symmF u9) (R.symmF u29) (R.symmF u28) (R.symmF u4) (R.symmF u10)); let u32 := of_f (fun u_h => c10108 u30 u_h u19); R.transC (R.symm 0 23 u31) u32 u23
  have c10159 : R.eq 20 24 = false → False := fun a0 => let u0 := of_f (fun u_h => c10158 u_h a0); c10156 u0 a0
  have c10172 : R.eq 5 26 = false → False := fun a0 => let u0 := hm9879; let u1 := hm9894; let u2 := hm9908; let u3 := hm9944; let u4 := hm9961; let u5 := hm9965; let u6 := hm9974; let u7 := hm9975; let u8 := hm10001; let u9 := hm10015; let u10 := hm10025; let u11 := hm10034; let u12 := of_f (fun u_h => c10159 u_h); let u13 := R.transF1 (R.symm 20 24 u12) u9; let u14 := R.transF1 u12 u7; let u15 := R.transF1 (R.symm 20 24 u12) u3; let u16 := of_f (fun u_h => c10054 u_h u15 a0); let u17 := of_f (fun u_h => c10147 u_h a0 u13); let u18 := R.transF1 u16 u11; let u19 := R.transF1 (R.symm 5 14 u17) u18; let u20 := R.transF1 (R.symm 5 14 u17) u5; let u21 := R.transF1 (R.symm 5 14 u17) u0; let u22 := of_f (fun u_h => c10069 u_h u19 u21); let u23 := R.transF2 u22 u11; let u24 := of_f (fun u_h => c10056 u23 u15 u_h); let u25 := of_f (fun u_h => c10092 u20 u_h u14); let u26 := R.transF1 (R.symm 9 26 u24) u8; let u27 := R.transF2 (R.symm 3 20 u25) (R.symmF u1); hr9953 (R.symmF u4) (R.symmF a0) (R.symmF u26) (R.symmF u10) (R.symmF u27) (R.symmF u5)
  exact let u0 := hm9841; let u1 := hm9870; let u2 := hm9879; let u3 := hm9880; let u4 := hm9894; let u5 := hm9908; let u6 := hm9931; let u7 := hm9939; let u8 := hm9944; let u9 := hm9945; let u10 := hm9952; let u11 := hm9955; let u12 := hm9961; let u13 := hm9974; let u14 := hm9975; let u15 := hm9984; let u16 := hm10004; let u17 := hm10015; let u18 := hm10025; let u19 := hm10034; let u20 := of_t (fun u_h => c10154 u_h); let u21 := of_f (fun u_h => c10159 u_h); let u22 := R.transF1 (R.symm 20 24 u21) u17; let u23 := R.transF1 (R.symm 20 24 u21) u8; let u24 := R.transF1 u21 u13; let u25 := R.transF1 (R.symm 20 24 u21) u4; let u26 := of_f (fun u_h => c10172 u_h); let u27 := R.transF2 (R.symm 5 26 u26) u20; let u28 := R.transF2 (R.symm 5 26 u26) (R.symmF u3); let u29 := of_f (fun u_h => c10079 u24 u27 u_h); let u30 := of_f (fun u_h => c10111 u28 u24 u_h); let u31 := of_f (fun u_h => c10095 u28 u_h u22); let u32 := R.transF1 (R.symm 12 27 u29) u6; let u33 := R.transF1 (R.symm 12 27 u29) u9; let u34 := R.transF2 (R.symm 8 20 u30) u7; let u35 := R.transF1 (R.symm 8 24 u31) u1; let u36 := of_f (fun u_h => c10143 u_h u32 u34); let u37 := of_f (fun u_h => c10082 u_h u33 u34); let u38 := of_f (fun u_h => c10087 u_h u27 u34); let u39 := of_f (fun u_h => c10045 u35 u_h u25); let u40 := R.transF2 (R.symm 1 19 u36) (R.symmF u10); let u41 := R.transF1 (R.symm 2 19 u37) u15; let u42 := R.transF1 (R.symm 5 19 u38) u2; let u43 := R.transF1 (R.symm 1 26 u39) (R.symmF u40); let u44 := R.symm 9 0 (r4_4 hr9836 (R.symmF u10) (R.symmF u42) (R.symmF u41) (R.symmF u5) (R.symmF u0)); let u45 := of_f (fun u_h => c10056 u_h u23 u43); R.transC u44 u45 u19

theorem bad24_145 : ¬ PathGood 2 4 (codeToTourney 8 16996) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 16996 c
  have hm9858 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm9880 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm10006 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9841 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9961 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm10072 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9847 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm10018 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm10069 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm9890 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9996 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9913 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9975 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10078 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9852 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9973 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm10074 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9933 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm10014 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9869 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm9956 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9862 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9906 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm9935 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm10075 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9918 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm9877 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm10038 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm9922 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm10007 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm9836 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9849 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9859 : R.eq 6 14 = false := hm2_of hnomono 0 4 5 rfl
  have hm9893 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm9833 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9900 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm10083 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9939 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm10020 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10024 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9882 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9834 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm9974 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9978 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hr9892 : R.eq 5 9 = false → R.eq 5 7 = false → R.eq 5 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 2 3 4 1 0 rfl
  have hr9905 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 7 6 3 1 2 rfl
  have hr9916 : R.eq 4 0 = false → R.eq 4 6 = false → R.eq 4 8 = false → R.eq 0 6 = false → R.eq 0 8 = false → R.eq 6 8 = false → False := hr4_of hnorain 3 1 0 4 2 rfl
  have hr10070 : R.eq 5 4 = false → R.eq 5 0 = false → R.eq 5 6 = false → R.eq 4 0 = false → R.eq 4 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 2 3 1 0 4 rfl
  have hr9959 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 6 5 2 3 rfl
  have hr9960 : R.eq 6 7 = false → R.eq 6 2 = false → R.eq 6 5 = false → R.eq 7 2 = false → R.eq 7 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 0 4 1 2 3 rfl
  have hr9971 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 7 6 4 5 3 rfl
  have hr9994 : R.eq 27 20 = false → R.eq 27 10 = false → R.eq 27 6 = false → R.eq 20 10 = false → R.eq 20 6 = false → R.eq 10 6 = false → False := hr4_of hnorain 7 6 5 0 4 rfl
  have hr10004 : R.eq 4 2 = false → R.eq 4 1 = false → R.eq 4 6 = false → R.eq 2 1 = false → R.eq 2 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 3 1 2 0 4 rfl
  have hr10011 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 7 6 5 3 0 rfl
  have hr10028 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 11 = false → R.eq 19 14 = false → R.eq 19 11 = false → R.eq 14 11 = false → False := hr4_of hnorain 7 6 4 5 1 rfl
  have hr10035 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 4 = false → R.eq 8 5 = false → R.eq 8 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 4 2 3 1 rfl
  have hr10073 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 7 6 5 3 4 rfl
  have hr10082 : R.eq 2 5 = false → R.eq 2 3 = false → R.eq 2 6 = false → R.eq 5 3 = false → R.eq 5 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 1 2 3 0 4 rfl
  have hr9946 : R.eq 11 0 = false → R.eq 11 6 = false → R.eq 11 8 = false → R.eq 0 6 = false → R.eq 0 8 = false → R.eq 6 8 = false → False := hr4_of hnorain 5 1 0 4 2 rfl
  have hr9886 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 6 = false → R.eq 16 0 = false → R.eq 16 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 7 6 1 0 4 rfl
  have c10099 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9880; let u2 := hm10006; hr9892 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10107 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9841; let u1 := hm9961; let u2 := hm10072; hr9905 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10114 : R.eq 0 8 = false → R.eq 4 6 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm10018; let u2 := hm10069; hr9916 (R.symmF u0) a1 a2 u2 a0 u1
  have c10122 : R.eq 4 6 = false → R.eq 5 6 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9890; let u2 := hm9996; let u3 := hm10018; let u4 := hm10069; let u5 := of_f (fun u_h => c10114 u_h a0 a2); let u6 := R.transF2 (R.symm 0 8 u5) (R.symmF u2); hr10070 (R.symmF u1) (R.symmF u6) a1 (R.symmF u0) a0 u4
  have c10146 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9913; let u1 := hm9975; let u2 := hm10078; hr9959 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10147 : R.eq 2 6 = false → R.eq 5 6 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9973; let u2 := hm10074; hr9960 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c10155 : R.eq 13 19 = false → R.eq 13 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9933; let u2 := hm10014; hr9971 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10173 : R.eq 6 20 = false → R.eq 6 27 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9869; let u1 := hm9956; let u2 := hm9975; hr9994 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10179 : R.eq 1 4 = false → R.eq 2 6 = false → R.eq 4 6 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9906; let u2 := hm9961; hr10004 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c10184 : R.eq 3 20 = false → R.eq 3 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9935; let u1 := hm9975; let u2 := hm10075; hr10011 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10195 : R.eq 11 19 = false → R.eq 11 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9918; let u2 := hm9933; hr10028 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10202 : R.eq 4 8 = false → R.eq 4 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9890; let u2 := hm9996; hr10035 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10232 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9975; let u1 := hm10038; let u2 := hm10075; hr10073 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10237 : R.eq 2 3 = false → R.eq 2 6 = false → R.eq 5 6 = false → False := fun a0 a1 a2 => let u0 := hm9922; let u1 := hm10007; let u2 := hm10074; hr10082 u2 a0 a1 (R.symmF u1) a2 u0
  have c10242 : R.eq 14 27 = true → False := fun a0 => let u0 := hm9836; let u1 := hm9849; let u2 := hm9859; let u3 := hm9880; let u4 := hm9893; let u5 := hm9922; let u6 := hm9975; let u7 := hm10007; let u8 := hm10014; let u9 := hm10075; let u10 := hm10078; let u11 := R.transF1 (R.symm 14 27 a0) u2; let u12 := R.transF1 (R.symm 14 27 a0) u4; let u13 := R.transF1 (R.symm 14 27 a0) u8; let u14 := R.transF1 (R.symm 14 27 a0) u0; let u15 := R.transF1 (R.symm 14 27 a0) u1; let u16 := of_f (fun u_h => c10173 u_h u11 u12); let u17 := of_f (fun u_h => c10232 u_h u14 u13); let u18 := R.transF1 (R.symm 6 20 u16) u5; let u19 := R.transF1 (R.symm 9 20 u17) u3; let u20 := of_f (fun u_h => c10184 u18 u_h u13); let u21 := of_f (fun u_h => c10146 u19 u_h u15); R.transC u20 (R.symm 5 27 u21) u7
  have c10244 : R.eq 6 19 = false → R.eq 11 19 = true → False := fun a0 a1 => let u0 := hm9833; let u1 := hm9847; let u2 := hm9877; let u3 := hm9900; let u4 := hm9973; let u5 := hm9996; let u6 := hm10006; let u7 := hm10018; let u8 := hm10069; let u9 := hm10083; let u10 := R.transF1 a1 a0; let u11 := R.transF1 a1 u2; let u12 := r4_4 hr9946 (R.symmF u9) (R.symmF u10) (R.symmF u11) u8 u7; let u13 := R.transF2 (R.symm 0 8 u12) u0; let u14 := R.transF2 (R.symm 0 8 u12) (R.symmF u5); let u15 := of_f (fun u_h => c10099 u14 u13 u_h); let u16 := R.transF2 (R.symm 5 7 u15) (R.symmF u4); let u17 := R.transF2 (R.symm 5 7 u15) u3; let u18 := R.transF1 (R.symm 0 8 u12) (R.symmF u1); let u19 := of_f (fun u_h => c10122 u_h u16 u18); let u20 := of_f (fun u_h => c10202 u18 u_h u17); R.transC (R.symm 4 6 u19) u20 a0
  have c10245 : R.eq 4 6 = true → R.eq 11 19 = true → False := fun a0 a1 => let u0 := hm9890; let u1 := hm9900; let u2 := hm9933; let u3 := hm9935; let u4 := hm9939; let u5 := hm9961; let u6 := hm9973; let u7 := hm10014; let u8 := hm10018; let u9 := hm10020; let u10 := hm10024; let u11 := hm10072; let u12 := hm10074; let u13 := of_t (fun u_h => c10242 u_h); let u14 := R.transF1 (R.symm 4 6 a0) (R.symmF u0); let u15 := R.transF2 (R.symm 4 6 a0) u8; let u16 := of_f (fun u_h => c10244 u_h a1); let u17 := R.transF1 (R.symm 11 19 a1) u4; let u18 := R.transF1 u16 u17; let u19 := of_f (fun u_h => c10147 u18 u14 u_h); let u20 := of_f (fun u_h => c10237 u_h u18 u14); let u21 := R.transF2 (R.symm 5 7 u19) u1; let u22 := R.transF2 (R.symm 2 3 u20) u10; let u23 := of_f (fun u_h => c10202 u15 u_h u21); let u24 := R.transF2 (R.symm 4 19 u23) u2; let u25 := of_f (fun u_h => c10107 u22 u_h u24); let u26 := R.transF2 a0 u9; let u27 := R.transF1 (R.symm 6 19 u16) (R.symmF u26); let u28 := R.transF2 (R.symm 2 3 u20) u3; let u29 := R.transF1 (R.symm 2 27 u25) (R.symmF u28); c10155 u27 u29 u13
  have c10246 : R.eq 4 6 = false → R.eq 4 8 = false → False := fun a0 a1 => let u0 := hm9833; let u1 := hm9973; let u2 := hm9996; let u3 := hm10006; let u4 := hm10018; let u5 := hm10069; let u6 := of_f (fun u_h => c10114 u_h a0 a1); let u7 := of_f (fun u_h => c10122 a0 u_h a1); let u8 := R.transF2 (R.symm 0 8 u6) u0; let u9 := R.transF2 (R.symm 0 8 u6) (R.symmF u2); let u10 := R.transF2 (R.symm 5 6 u7) u1; c10099 u9 u8 u10
  have c10247 : R.eq 4 6 = false → R.eq 2 6 = false → False := fun a0 a1 => let u0 := hm9882; let u1 := of_f (fun u_h => c10179 u_h a1 a0); let u2 := of_f (fun u_h => c10246 a0 u_h); R.transC u1 u2 u0
  have c10248 : R.eq 11 19 = true → False := fun a0 => let u0 := hm9939; let u1 := of_t (fun u_h => c10245 u_h a0); let u2 := of_f (fun u_h => c10247 u1 u_h); let u3 := of_f (fun u_h => c10244 u_h a0); let u4 := R.transF1 (R.symm 11 19 a0) u0; R.transC u2 u3 u4
  have c10256 : R.eq 2 6 = true → False := fun a0 => let u0 := hm9834; let u1 := hm9939; let u2 := hm9974; let u3 := hm9978; let u4 := hm10069; let u5 := hm10083; let u6 := of_t (fun u_h => c10242 u_h); let u7 := of_t (fun u_h => c10248 u_h); let u8 := of_f (fun u_h => c10195 u7 u_h u6); let u9 := R.transF1 (R.symm 11 27 u8) u5; let u10 := R.transF1 (R.symm 11 27 u8) u1; let u11 := R.transF2 a0 u0; let u12 := R.transF2 a0 u10; hr9886 (R.symmF u2) (R.symmF u9) (R.symmF u12) (R.symmF u3) (R.symmF u11) u4
  exact let u0 := hm9890; let u1 := hm9900; let u2 := hm9933; let u3 := hm9939; let u4 := hm9961; let u5 := hm9973; let u6 := hm10018; let u7 := hm10024; let u8 := hm10072; let u9 := hm10074; let u10 := of_t (fun u_h => c10242 u_h); let u11 := of_t (fun u_h => c10248 u_h); let u12 := of_f (fun u_h => c10195 u11 u_h u10); let u13 := R.transF1 (R.symm 11 27 u12) u3; let u14 := of_t (fun u_h => c10256 u_h); let u15 := of_f (fun u_h => c10247 u_h u14); let u16 := R.transF1 (R.symm 4 6 u15) (R.symmF u0); let u17 := R.transF2 (R.symm 4 6 u15) u6; let u18 := of_f (fun u_h => c10237 u_h u14 u16); let u19 := of_f (fun u_h => c10147 u14 u16 u_h); let u20 := R.transF2 (R.symm 2 3 u18) u7; let u21 := R.transF2 (R.symm 5 7 u19) u1; let u22 := of_f (fun u_h => c10107 u20 u13 u_h); let u23 := of_f (fun u_h => c10202 u17 u_h u21); R.transC (R.symm 4 19 u23) u22 u2

theorem bad24_146 : ¬ PathGood 2 4 (codeToTourney 8 17057) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 17057 c
  have hm9831 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9847 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm10050 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9876 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm9900 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm9919 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9869 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9878 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9961 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm9905 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9956 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9996 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9857 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm10035 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9834 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9858 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm10042 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9951 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm9977 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9987 : R.eq 0 7 = false := hm2_of hnomono 0 1 4 rfl
  have hm9989 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm9923 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9922 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm10000 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10014 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm10045 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9930 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm10039 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm9851 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm9870 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9842 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9889 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9909 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm9960 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9999 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm10049 : R.eq 7 14 = false := hm2_of hnomono 1 4 5 rfl
  have hm9946 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9954 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm9962 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm9948 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm9963 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10002 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hr9856 : R.eq 19 14 = false → R.eq 19 12 = false → R.eq 19 5 = false → R.eq 14 12 = false → R.eq 14 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 6 4 5 2 3 rfl
  have hr9888 : R.eq 12 5 = false → R.eq 12 9 = false → R.eq 12 6 = false → R.eq 5 9 = false → R.eq 5 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 5 2 3 4 0 rfl
  have hr9928 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 12 = false → R.eq 19 14 = false → R.eq 19 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 7 6 4 5 2 rfl
  have hr9932 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr9943 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 6 5 2 3 rfl
  have hr9949 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 7 6 4 5 3 rfl
  have hr9973 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 7 6 2 0 1 rfl
  have hr9975 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 7 6 3 4 5 rfl
  have hr9978 : R.eq 0 7 = false → R.eq 0 8 = false → R.eq 0 5 = false → R.eq 7 8 = false → R.eq 7 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 0 1 4 2 3 rfl
  have hr10008 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 3 = false → R.eq 8 5 = false → R.eq 8 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 4 2 3 0 rfl
  have hr10015 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 14 13 = false → R.eq 14 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 6 4 5 3 0 rfl
  have hr10020 : R.eq 13 4 = false → R.eq 13 7 = false → R.eq 13 8 = false → R.eq 4 7 = false → R.eq 4 8 = false → R.eq 7 8 = false → False := hr4_of hnorain 5 3 1 4 2 rfl
  have hr10043 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 7 6 5 3 4 rfl
  have hr10044 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 7 6 4 0 1 rfl
  have hr10047 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 7 = false → R.eq 17 2 = false → R.eq 17 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 7 6 2 1 4 rfl
  have hr10056 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 7 = false → R.eq 18 4 = false → R.eq 18 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 7 6 3 1 4 rfl
  have hr9885 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 7 = false → R.eq 20 11 = false → R.eq 20 7 = false → R.eq 11 7 = false → False := hr4_of hnorain 7 6 5 1 4 rfl
  have hr9883 : R.eq 5 4 = false → R.eq 5 7 = false → R.eq 5 6 = false → R.eq 4 7 = false → R.eq 4 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 2 3 1 4 0 rfl
  have c10066 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9847; let u2 := hm10050; hr9856 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10075 : R.eq 5 6 = false → R.eq 6 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9876; let u1 := hm9900; let u2 := hm10050; hr9888 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c10098 : R.eq 12 19 = false → R.eq 12 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9847; let u2 := hm9919; hr9928 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10100 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm9869; let u1 := hm9878; let u2 := hm9961; hr9932 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10105 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9905; let u1 := hm9956; let u2 := hm10050; hr9943 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10108 : R.eq 13 19 = false → R.eq 13 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9919; let u2 := hm9996; hr9949 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10121 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9961; let u2 := hm10035; hr9973 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10123 : R.eq 9 27 = false → R.eq 14 18 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9858; let u2 := hm10042; hr9975 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10124 : R.eq 0 5 = false → R.eq 0 8 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm9951; let u1 := hm9977; let u2 := hm9987; hr9978 u2 a1 a0 u0 (R.symmF a2) (R.symmF u1)
  have c10144 : R.eq 3 8 = false → R.eq 3 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9869; let u1 := hm9977; let u2 := hm9989; hr10008 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10150 : R.eq 3 14 = false → R.eq 3 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9923; let u2 := hm9996; hr10015 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10155 : R.eq 4 8 = false → R.eq 7 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9922; let u1 := hm9951; let u2 := hm10000; hr10020 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c10172 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9956; let u1 := hm10014; let u2 := hm10045; hr10043 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10173 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9919; let u1 := hm9930; let u2 := hm10039; hr10044 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10175 : R.eq 2 27 = false → R.eq 7 17 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9870; let u2 := hm10035; hr10047 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10181 : R.eq 4 27 = false → R.eq 7 18 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9842; let u1 := hm9922; let u2 := hm10042; hr10056 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10186 : R.eq 14 27 = true → False := fun a0 => let u0 := hm9834; let u1 := hm9847; let u2 := hm9858; let u3 := hm9876; let u4 := hm9889; let u5 := hm9909; let u6 := hm9956; let u7 := hm9960; let u8 := hm9996; let u9 := hm9999; let u10 := hm10045; let u11 := hm10049; let u12 := hm10050; let u13 := R.transF1 (R.symm 14 27 a0) u8; let u14 := R.transF1 (R.symm 14 27 a0) u0; let u15 := R.transF1 (R.symm 14 27 a0) u11; let u16 := R.transF1 (R.symm 14 27 a0) u5; let u17 := R.transF1 (R.symm 14 27 a0) u1; let u18 := of_f (fun u_h => c10172 u_h u14 u13); let u19 := R.symm 20 7 (r4_4 hr9885 (R.symmF u6) (R.symmF u16) (R.symmF u15) (R.symmF u7) (R.symmF u9)); let u20 := R.transF1 (R.symm 9 20 u18) (R.symmF u2); let u21 := R.transF1 (R.symm 9 20 u18) u3; let u22 := R.transF2 (R.symm 7 20 u19) (R.symmF u20); let u23 := of_f (fun u_h => c10181 u_h u22 u15); let u24 := of_f (fun u_h => c10105 u21 u_h u17); R.transC u23 (R.symm 5 27 u24) u4
  have c10187 : R.eq 12 19 = true → R.eq 13 19 = true → False := fun a0 a1 => let u0 := hm9900; let u1 := hm9923; let u2 := hm9930; let u3 := hm9946; let u4 := hm9954; let u5 := hm9961; let u6 := hm9962; let u7 := hm9987; let u8 := hm10014; let u9 := hm10050; let u10 := R.transF1 (R.symm 13 19 a1) u1; let u11 := R.transF1 (R.symm 12 19 a0) u3; let u12 := R.transF1 a0 u2; let u13 := R.transF1 (R.symm 12 19 a0) u9; let u14 := of_f (fun u_h => c10144 u_h u10 u13); let u15 := R.transF1 (R.symm 3 8 u14) u6; let u16 := R.transF1 (R.symm 13 19 a1) u8; let u17 := of_f (fun u_h => c10100 u15 u_h u11); let u18 := R.transF1 a0 u16; let u19 := R.transF2 (R.symm 0 19 u17) (R.symmF u13); let u20 := of_f (fun u_h => c10124 u19 u15 u_h); let u21 := of_f (fun u_h => c10075 u_h u12 u18); R.transC (R.symm 5 6 u21) u20 u4
  have c10188 : R.eq 5 19 = false → R.eq 13 19 = true → False := fun a0 a1 => let u0 := hm9923; let u1 := hm9946; let u2 := hm9948; let u3 := hm9962; let u4 := hm9987; let u5 := hm10035; let u6 := hm10049; let u7 := hm10050; let u8 := of_t (fun u_h => c10186 u_h); let u9 := of_t (fun u_h => c10187 u_h a1); let u10 := of_f (fun u_h => c10098 u9 u_h u8); let u11 := R.transF1 (R.symm 12 27 u10) u1; let u12 := of_f (fun u_h => c10066 u_h a0 u9); let u13 := R.transF1 (R.symm 13 19 a1) u0; let u14 := R.transF1 (R.symm 12 27 u10) u7; let u15 := R.transF2 (R.symm 5 14 u12) (R.symmF u6); let u16 := of_f (fun u_h => c10144 u_h u13 a0); let u17 := R.transF1 (R.symm 3 8 u16) u3; let u18 := of_f (fun u_h => c10124 u_h u17 u15); let u19 := R.transF2 (R.symm 0 5 u18) u14; let u20 := R.transF2 (R.symm 0 5 u18) u2; c10121 u20 u19 u11
  have c10189 : R.eq 5 7 = false → R.eq 0 8 = false → R.eq 13 19 = true → False := fun a0 a1 a2 => let u0 := hm9919; let u1 := hm9946; let u2 := hm9948; let u3 := hm9987; let u4 := hm10035; let u5 := of_t (fun u_h => c10186 u_h); let u6 := of_f (fun u_h => c10188 u_h a2); let u7 := of_t (fun u_h => c10187 u_h a2); let u8 := of_f (fun u_h => c10098 u7 u_h u5); let u9 := of_f (fun u_h => c10124 u_h a1 a0); let u10 := R.transF2 (R.symm 5 19 u6) u0; let u11 := R.transF1 (R.symm 12 27 u8) u1; let u12 := R.transF2 (R.symm 0 5 u9) u10; let u13 := R.transF2 (R.symm 0 5 u9) u2; c10121 u13 u12 u11
  have c10190 : R.eq 5 7 = true → R.eq 12 27 = true → False := fun a0 a1 => let u0 := hm9948; let u1 := hm9963; let u2 := hm10050; let u3 := R.transF2 a0 u0; let u4 := R.transF2 a0 u2; let u5 := R.transF1 (R.symm 12 27 a1) u1; let u6 := of_f (fun u_h => c10175 u5 u3 u_h); R.transC u6 (R.symm 12 27 a1) u4
  have c10191 : R.eq 13 19 = true → False := fun a0 => let u0 := hm9869; let u1 := hm9889; let u2 := hm9922; let u3 := hm9930; let u4 := hm9954; let u5 := hm10039; let u6 := of_t (fun u_h => c10186 u_h); let u7 := of_f (fun u_h => c10188 u_h a0); let u8 := of_t (fun u_h => c10187 u_h a0); let u9 := R.transF1 a0 u0; let u10 := R.transF2 (R.symm 5 19 u7) (R.symmF u3); let u11 := R.trans 5 19 13 u7 (R.symm 13 19 a0); let u12 := of_f (fun u_h => c10098 u8 u_h u6); let u13 := of_t (fun u_h => c10190 u_h u12); let u14 := R.transF1 (R.symm 5 13 u11) (R.symmF u13); let u15 := r4_4 hr9883 (R.symmF u1) u13 u10 u2 (R.symmF u4); let u16 := of_f (fun u_h => c10189 u13 u_h a0); let u17 := of_f (fun u_h => c10155 u_h u14 u9); let u18 := R.transF1 u15 u5; R.transC u16 (R.symm 4 8 u17) u18
  exact let u0 := hm9954; let u1 := hm9962; let u2 := hm9987; let u3 := hm9996; let u4 := hm10000; let u5 := hm10002; let u6 := hm10014; let u7 := hm10042; let u8 := hm10049; let u9 := of_t (fun u_h => c10186 u_h); let u10 := of_t (fun u_h => c10191 u_h); let u11 := of_f (fun u_h => c10108 u10 u_h u9); let u12 := R.transF1 (R.symm 13 27 u11) u6; let u13 := R.transF1 (R.symm 13 27 u11) u4; let u14 := of_f (fun u_h => c10123 u12 u_h u9); let u15 := R.transF1 u14 u5; let u16 := R.transF1 (R.symm 14 18 u14) u8; let u17 := of_f (fun u_h => c10150 u15 u_h u10); let u18 := of_f (fun u_h => c10181 u13 u16 u_h); let u19 := R.transF1 (R.symm 3 19 u17) u1; let u20 := R.transF1 (R.symm 7 27 u18) u2; let u21 := R.transF1 (R.symm 7 27 u18) u0; c10173 u19 u20 u21

theorem bad24_147 : ¬ PathGood 2 4 (codeToTourney 8 17058) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 17058 c
  have hm9848 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9970 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm10006 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9833 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9897 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm10019 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm9881 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm9957 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm10053 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9851 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9933 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9914 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9964 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10073 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9873 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9999 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9936 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm9962 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm9837 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9857 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm10064 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10010 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9845 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9960 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm9893 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9983 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm10050 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm9971 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10068 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9919 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm9969 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10004 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm10072 : R.eq 7 14 = false := hm2_of hnomono 1 4 5 rfl
  have hm9862 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm9852 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm9874 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9905 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm9943 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hr9850 : R.eq 13 4 = false → R.eq 13 0 = false → R.eq 13 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 3 1 0 2 rfl
  have hr9853 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 5 3 4 2 1 rfl
  have hr9889 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 9 = false → R.eq 17 5 = false → R.eq 17 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 7 6 2 3 4 rfl
  have hr9941 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 12 = false → R.eq 19 14 = false → R.eq 19 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 7 6 4 5 2 rfl
  have hr9951 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 6 5 2 3 rfl
  have hr9955 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr9958 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 7 6 4 5 3 rfl
  have hr9972 : R.eq 13 4 = false → R.eq 13 7 = false → R.eq 13 6 = false → R.eq 4 7 = false → R.eq 4 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 5 3 1 4 0 rfl
  have hr9980 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 7 6 3 4 5 rfl
  have hr10011 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 4 2 1 0 rfl
  have hr10014 : R.eq 18 4 = false → R.eq 18 7 = false → R.eq 18 8 = false → R.eq 4 7 = false → R.eq 4 8 = false → R.eq 7 8 = false → False := hr4_of hnorain 6 3 1 4 2 rfl
  have hr10016 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 4 = false → R.eq 8 5 = false → R.eq 8 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 4 2 3 1 rfl
  have hr10025 : R.eq 0 1 = false → R.eq 0 5 = false → R.eq 0 9 = false → R.eq 1 5 = false → R.eq 1 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 1 0 2 3 4 rfl
  have hr10049 : R.eq 9 14 = false → R.eq 9 12 = false → R.eq 9 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 3 4 5 2 1 rfl
  have hr10056 : R.eq 19 14 = false → R.eq 19 12 = false → R.eq 19 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 4 5 2 1 rfl
  have hr10066 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 7 6 5 3 4 rfl
  have hr10078 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 7 = false → R.eq 18 4 = false → R.eq 18 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 7 6 3 1 4 rfl
  have hr9887 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 7 = false → R.eq 20 11 = false → R.eq 20 7 = false → R.eq 11 7 = false → False := hr4_of hnorain 7 6 5 1 4 rfl
  have c10085 : R.eq 0 13 = false → R.eq 1 4 = false → R.eq 1 13 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9970; let u2 := hm10006; hr9850 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10086 : R.eq 2 9 = false → R.eq 2 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9897; let u2 := hm10019; hr9853 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10099 : R.eq 5 27 = false → R.eq 9 17 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9881; let u1 := hm9957; let u2 := hm10053; hr9889 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10130 : R.eq 12 19 = false → R.eq 12 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9851; let u2 := hm9933; hr9941 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10136 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9914; let u1 := hm9964; let u2 := hm10073; hr9951 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10138 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9873; let u1 := hm9897; let u2 := hm9933; hr9955 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10140 : R.eq 13 19 = false → R.eq 13 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9933; let u2 := hm9999; hr9958 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10146 : R.eq 4 6 = false → R.eq 6 13 = false → R.eq 7 13 = false → False := fun a0 a1 a2 => let u0 := hm9936; let u1 := hm9962; let u2 := hm10006; hr9972 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c10154 : R.eq 9 27 = false → R.eq 14 18 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9857; let u2 := hm10064; hr9980 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10173 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm9873; let u1 := hm9897; let u2 := hm10010; hr10011 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10176 : R.eq 4 8 = false → R.eq 7 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm9936; let u2 := hm9960; hr10014 (R.symmF u0) (R.symmF a1) (R.symmF a2) u1 a0 u2
  have c10178 : R.eq 4 8 = false → R.eq 4 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9873; let u1 := hm9893; let u2 := hm9983; hr10016 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10185 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 1 9 = false → False := fun a0 a1 a2 => let u0 := hm9881; let u1 := hm9970; let u2 := hm10050; hr10025 u1 a0 a1 u2 a2 u0
  have c10207 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9851; let u2 := hm9971; hr10049 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10211 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9851; let u2 := hm9971; hr10056 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10219 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9964; let u1 := hm10019; let u2 := hm10068; hr10066 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10226 : R.eq 4 27 = false → R.eq 7 18 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm9936; let u2 := hm10064; hr10078 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10231 : R.eq 14 27 = true → False := fun a0 => let u0 := hm9837; let u1 := hm9851; let u2 := hm9857; let u3 := hm9881; let u4 := hm9893; let u5 := hm9919; let u6 := hm9964; let u7 := hm9969; let u8 := hm9999; let u9 := hm10004; let u10 := hm10068; let u11 := hm10072; let u12 := hm10073; let u13 := R.transF1 (R.symm 14 27 a0) u8; let u14 := R.transF1 (R.symm 14 27 a0) u0; let u15 := R.transF1 (R.symm 14 27 a0) u11; let u16 := R.transF1 (R.symm 14 27 a0) u5; let u17 := R.transF1 (R.symm 14 27 a0) u1; let u18 := of_f (fun u_h => c10219 u_h u14 u13); let u19 := R.symm 20 7 (r4_4 hr9887 (R.symmF u6) (R.symmF u16) (R.symmF u15) (R.symmF u7) (R.symmF u9)); let u20 := R.transF1 (R.symm 9 20 u18) (R.symmF u2); let u21 := R.transF1 (R.symm 9 20 u18) u3; let u22 := R.transF2 (R.symm 7 20 u19) (R.symmF u20); let u23 := of_f (fun u_h => c10226 u_h u22 u15); let u24 := of_f (fun u_h => c10136 u21 u_h u17); R.transC u23 (R.symm 5 27 u24) u4
  have c10232 : R.eq 13 19 = true → R.eq 12 19 = true → False := fun a0 a1 => let u0 := hm9848; let u1 := hm9862; let u2 := hm9873; let u3 := hm9897; let u4 := hm9971; let u5 := hm10006; let u6 := hm10010; let u7 := hm10019; let u8 := hm10050; let u9 := hm10073; let u10 := R.transF1 (R.symm 12 19 a1) u4; let u11 := R.transF1 a0 u10; let u12 := R.transF1 a0 u2; let u13 := of_f (fun u_h => c10086 u_h u11 u12); let u14 := R.transF1 (R.symm 13 19 a0) u5; let u15 := R.transF1 (R.symm 12 19 a1) u9; let u16 := R.transF1 (R.symm 2 9 u13) u6; let u17 := R.transF1 (R.symm 2 9 u13) u1; let u18 := of_f (fun u_h => c10178 u_h u14 u15); let u19 := of_f (fun u_h => c10185 u_h u16 u17); let u20 := R.transF1 (R.symm 4 8 u18) u0; let u21 := R.transF2 (R.symm 0 5 u19) u15; c10173 u20 u21 u10
  have c10233 : R.eq 12 19 = true → False := fun a0 => let u0 := hm9852; let u1 := hm9960; let u2 := hm9971; let u3 := hm9999; let u4 := hm10006; let u5 := hm10019; let u6 := hm10064; let u7 := hm10072; let u8 := of_t (fun u_h => c10231 u_h); let u9 := of_t (fun u_h => c10232 u_h a0); let u10 := of_f (fun u_h => c10140 u9 u_h u8); let u11 := R.transF1 (R.symm 13 27 u10) u5; let u12 := of_f (fun u_h => c10154 u11 u_h u8); let u13 := R.transF1 (R.symm 14 18 u12) u7; let u14 := R.transF1 (R.symm 12 19 a0) u2; let u15 := R.transF1 (R.symm 13 27 u10) u4; let u16 := of_f (fun u_h => c10226 u15 u13 u_h); let u17 := R.transF1 (R.symm 7 27 u16) u0; let u18 := of_f (fun u_h => c10138 u14 u17 u_h); R.transC u16 (R.symm 8 27 u18) u1
  have c10241 : R.eq 2 19 = false → False := fun a0 => let u0 := hm9833; let u1 := hm9874; let u2 := hm9897; let u3 := hm9957; let u4 := hm9971; let u5 := hm9999; let u6 := hm10006; let u7 := hm10019; let u8 := hm10053; let u9 := hm10064; let u10 := hm10072; let u11 := hm10073; let u12 := of_t (fun u_h => c10231 u_h); let u13 := of_t (fun u_h => c10233 u_h); let u14 := of_f (fun u_h => c10130 u13 u_h u12); let u15 := R.transF1 (R.symm 12 27 u14) u4; let u16 := R.transF1 (R.symm 12 27 u14) u11; let u17 := of_f (fun u_h => c10138 a0 u15 u_h); let u18 := of_f (fun u_h => c10211 u_h a0 u13); let u19 := R.transF2 (R.symm 8 27 u17) (R.symmF u9); let u20 := R.transF1 (R.symm 8 27 u17) (R.symmF u0); let u21 := of_f (fun u_h => c10099 u16 u_h u20); let u22 := R.transF1 u21 u1; let u23 := R.transF2 (R.symm 2 14 u18) (R.symmF u5); let u24 := of_f (fun u_h => c10154 u20 u_h u12); let u25 := of_f (fun u_h => c10086 u22 u23 u_h); let u26 := R.transF1 (R.symm 14 18 u24) u10; let u27 := R.transF1 u25 u6; c10176 u27 u26 u19
  have c10249 : R.eq 13 27 = true → False := fun a0 => let u0 := hm9830; let u1 := hm9874; let u2 := hm9957; let u3 := hm10019; let u4 := hm10053; let u5 := hm10073; let u6 := of_t (fun u_h => c10231 u_h); let u7 := of_t (fun u_h => c10233 u_h); let u8 := of_f (fun u_h => c10130 u7 u_h u6); let u9 := R.transF1 (R.symm 12 27 u8) u5; let u10 := of_f (fun u_h => c10241 u_h); let u11 := R.transF2 (R.symm 2 19 u10) (R.symmF u0); let u12 := R.transF1 (R.symm 13 27 a0) u3; let u13 := of_f (fun u_h => c10099 u9 u_h u12); let u14 := R.transF1 u8 u12; let u15 := R.transF1 u13 u1; c10207 u15 u11 u14
  exact let u0 := hm9852; let u1 := hm9862; let u2 := hm9905; let u3 := hm9943; let u4 := hm9970; let u5 := hm9999; let u6 := hm10006; let u7 := hm10010; let u8 := of_t (fun u_h => c10231 u_h); let u9 := of_f (fun u_h => c10241 u_h); let u10 := R.transF1 (R.symm 2 19 u9) u7; let u11 := R.transF1 (R.symm 2 19 u9) u1; let u12 := R.transF1 (R.symm 2 19 u9) (R.symmF u0); let u13 := of_t (fun u_h => c10249 u_h); let u14 := of_f (fun u_h => c10140 u_h u13 u8); let u15 := R.transF1 u14 u10; let u16 := R.transF1 u14 u11; let u17 := R.transF1 u14 u3; let u18 := R.transF1 u14 u12; let u19 := of_f (fun u_h => c10085 u15 u_h u16); let u20 := of_f (fun u_h => c10146 u_h u17 u18); R.transC u19 u20 u2

theorem bad24_148 : ¬ PathGood 2 4 (codeToTourney 8 18080) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 18080 c
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm10022 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm10029 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9836 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9851 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9860 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9936 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9834 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm10010 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm10014 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm9876 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm10071 : R.eq 10 15 = false := R.symmF (hm2_of hnomono 6 0 5 rfl)
  have hm10097 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm10089 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9991 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9872 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9901 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm10034 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10002 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9873 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10078 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9898 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9916 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9921 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm10107 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9884 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm10077 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm9980 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10050 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm10092 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9846 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9882 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm9939 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm9988 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10027 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm10096 : R.eq 7 14 = false := hm2_of hnomono 1 4 5 rfl
  have hm9832 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9850 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9940 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9960 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm9968 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9853 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm9859 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9865 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm9947 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9972 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm9978 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm10100 : R.eq 15 27 = false := R.symmF (hm2_of hnomono 7 6 0 rfl)
  have hr9840 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 4 5 3 1 rfl
  have hr9922 : R.eq 18 9 = false → R.eq 18 14 = false → R.eq 18 12 = false → R.eq 9 14 = false → R.eq 9 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 6 3 4 5 2 rfl
  have hr9944 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 12 = false → R.eq 19 14 = false → R.eq 19 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 7 6 4 5 2 rfl
  have hr9982 : R.eq 5 3 = false → R.eq 5 10 = false → R.eq 5 11 = false → R.eq 3 10 = false → R.eq 3 11 = false → R.eq 10 11 = false → False := hr4_of hnorain 2 3 0 5 1 rfl
  have hr9986 : R.eq 15 10 = false → R.eq 15 12 = false → R.eq 15 5 = false → R.eq 10 12 = false → R.eq 10 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 6 0 5 2 3 rfl
  have hr9998 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 7 6 3 4 5 rfl
  have hr10023 : R.eq 15 10 = false → R.eq 15 12 = false → R.eq 15 2 = false → R.eq 10 12 = false → R.eq 10 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 0 5 2 1 rfl
  have hr10038 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 4 2 1 0 rfl
  have hr10044 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 3 = false → R.eq 8 5 = false → R.eq 8 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 4 2 3 0 rfl
  have hr10053 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr10054 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 5 2 3 1 rfl
  have hr10055 : R.eq 19 14 = false → R.eq 19 11 = false → R.eq 19 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 6 4 5 1 0 rfl
  have hr10087 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 10 = false → R.eq 8 1 = false → R.eq 8 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 6 4 2 0 5 rfl
  have hr10090 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 7 6 5 3 4 rfl
  have hr9892 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 7 = false → R.eq 20 11 = false → R.eq 20 7 = false → R.eq 11 7 = false → False := hr4_of hnorain 7 6 5 1 4 rfl
  have hr9847 : R.eq 10 12 = false → R.eq 10 5 = false → R.eq 10 9 = false → R.eq 12 5 = false → R.eq 12 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 0 5 2 3 4 rfl
  have hr9852 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 10 = false → R.eq 17 1 = false → R.eq 17 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 7 6 2 0 5 rfl
  have hr9893 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 3 = false → R.eq 17 5 = false → R.eq 17 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 7 6 2 3 0 rfl
  have hr9868 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 4 = false → R.eq 17 5 = false → R.eq 17 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 7 6 2 3 1 rfl
  have hr9890 : R.eq 5 4 = false → R.eq 5 7 = false → R.eq 5 6 = false → R.eq 4 7 = false → R.eq 4 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 2 3 1 4 0 rfl
  have c10110 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm10022; let u2 := hm10029; hr9840 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10141 : R.eq 9 12 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9851; let u2 := hm9860; hr9922 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c10159 : R.eq 12 19 = false → R.eq 12 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9851; let u2 := hm9936; hr9944 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10182 : R.eq 3 11 = false → R.eq 5 10 = false → R.eq 5 11 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm10010; let u2 := hm10014; hr9982 (R.symmF u1) a1 a2 u2 a0 u0
  have c10185 : R.eq 5 10 = false → R.eq 5 15 = false → R.eq 12 15 = false → False := fun a0 a1 a2 => let u0 := hm9876; let u1 := hm10071; let u2 := hm10097; hr9986 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10194 : R.eq 9 27 = false → R.eq 14 18 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9860; let u2 := hm10089; hr9998 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10211 : R.eq 2 10 = false → R.eq 2 15 = false → R.eq 12 15 = false → False := fun a0 a1 a2 => let u0 := hm9876; let u1 := hm9991; let u2 := hm10071; hr10023 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c10220 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm9872; let u1 := hm9901; let u2 := hm10034; hr10038 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10226 : R.eq 3 8 = false → R.eq 3 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9872; let u1 := hm10002; let u2 := hm10010; hr10044 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10234 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9873; let u1 := hm10034; let u2 := hm10078; hr10053 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10235 : R.eq 4 12 = false → R.eq 4 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm9898; let u1 := hm9916; let u2 := hm10097; hr10054 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10236 : R.eq 0 14 = false → R.eq 0 19 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9921; let u2 := hm10107; hr10055 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10263 : R.eq 1 19 = false → R.eq 8 10 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm9872; let u1 := hm9884; let u2 := hm10077; hr10087 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c10265 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9980; let u1 := hm10050; let u2 := hm10092; hr10090 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10282 : R.eq 14 27 = true → False := fun a0 => let u0 := hm9836; let u1 := hm9846; let u2 := hm9882; let u3 := hm9916; let u4 := hm9921; let u5 := hm9939; let u6 := hm9980; let u7 := hm9988; let u8 := hm10022; let u9 := hm10027; let u10 := hm10089; let u11 := hm10092; let u12 := hm10096; let u13 := hm10097; let u14 := R.transF2 (R.symm 14 27 a0) (R.symmF u10); let u15 := R.transF1 (R.symm 14 27 a0) u8; let u16 := R.transF1 (R.symm 14 27 a0) u0; let u17 := R.transF1 (R.symm 14 27 a0) u12; let u18 := R.transF1 (R.symm 14 27 a0) u4; let u19 := of_f (fun u_h => c10265 u_h u16 u15); let u20 := R.symm 20 7 (r4_4 hr9892 (R.symmF u6) (R.symmF u18) (R.symmF u17) (R.symmF u7) (R.symmF u9)); let u21 := R.transF2 (R.symm 9 20 u19) (R.symmF u3); let u22 := R.transF1 (R.symm 9 20 u19) u2; let u23 := R.transF1 (R.symm 7 20 u20) u5; let u24 := of_f (fun u_h => c10141 u21 u_h u14); let u25 := of_f (fun u_h => c10235 u_h u23 u22); R.transC u25 u24 u1
  have c10283 : R.eq 12 19 = true → False := fun a0 => let u0 := hm9832; let u1 := hm9846; let u2 := hm9850; let u3 := hm9876; let u4 := hm9882; let u5 := hm9936; let u6 := hm9940; let u7 := hm9960; let u8 := hm9968; let u9 := hm9991; let u10 := hm10002; let u11 := hm10014; let u12 := hm10022; let u13 := hm10029; let u14 := hm10089; let u15 := hm10097; let u16 := of_t (fun u_h => c10282 u_h); let u17 := R.transF2 (R.symm 12 19 a0) u5; let u18 := R.transF1 (R.symm 12 19 a0) u8; let u19 := R.transF1 (R.symm 12 19 a0) u3; let u20 := R.transF1 (R.symm 12 19 a0) u9; let u21 := R.transF1 (R.symm 12 19 a0) u15; let u22 := of_f (fun u_h => c10263 u18 u_h u19); let u23 := R.transF1 u22 u7; let u24 := R.transF1 u22 u11; let u25 := R.transF1 (R.symm 8 10 u22) u10; let u26 := R.transF1 (R.symm 8 10 u22) (R.symmF u0); let u27 := of_f (fun u_h => c10220 u23 u_h u20); let u28 := of_f (fun u_h => c10226 u24 u_h u21); let u29 := R.symm 12 9 (r4_4 hr9847 u3 (R.symmF u25) (R.symmF u26) (R.symmF u15) u4); let u30 := R.transF1 (R.symm 0 19 u27) (R.symmF u2); let u31 := R.transF1 (R.symm 3 19 u28) (R.symmF u6); let u32 := R.transF2 (R.symm 9 12 u29) u17; let u33 := of_f (fun u_h => c10110 u_h u30 u31); let u34 := of_f (fun u_h => c10194 u32 u_h u16); R.transC u33 u34 u1
  exact let u0 := hm9850; let u1 := hm9853; let u2 := hm9859; let u3 := hm9865; let u4 := hm9873; let u5 := hm9876; let u6 := hm9898; let u7 := hm9936; let u8 := hm9939; let u9 := hm9947; let u10 := hm9960; let u11 := hm9968; let u12 := hm9972; let u13 := hm9978; let u14 := hm9991; let u15 := hm10010; let u16 := hm10014; let u17 := hm10071; let u18 := hm10077; let u19 := hm10078; let u20 := hm10097; let u21 := hm10100; let u22 := hm10107; let u23 := of_t (fun u_h => c10282 u_h); let u24 := of_t (fun u_h => c10283 u_h); let u25 := of_f (fun u_h => c10159 u24 u_h u23); let u26 := R.transF1 (R.symm 12 27 u25) u11; let u27 := R.transF1 (R.symm 12 27 u25) u5; let u28 := R.transF2 (R.symm 12 27 u25) (R.symmF u21); let u29 := R.transF1 (R.symm 12 27 u25) u14; let u30 := R.transF1 (R.symm 12 27 u25) u20; let u31 := R.symm 17 10 (r4_4 hr9852 (R.symmF u19) (R.symmF u26) (R.symmF u27) (R.symmF u2) u18); let u32 := R.transF1 (R.symm 10 17 u31) u10; let u33 := R.transF1 (R.symm 10 17 u31) u16; let u34 := R.transF1 (R.symm 10 17 u31) u3; let u35 := R.transF1 u31 u4; let u36 := R.transF1 u31 u12; let u37 := of_f (fun u_h => c10234 u32 u_h u29); let u38 := R.symm 27 3 (r4_2 hr9893 (R.symmF u19) (R.symmF u30) (R.symmF u12) (R.symmF u33) (R.symmF u15)); let u39 := of_f (fun u_h => c10211 u35 u_h u28); let u40 := of_f (fun u_h => c10185 u36 u_h u28); let u41 := R.transF2 (R.symm 0 27 u37) (R.symmF u7); let u42 := R.transF1 (R.symm 0 27 u37) (R.symmF u0); let u43 := R.transF2 (R.symm 0 27 u37) (R.symmF u23); let u44 := R.transF1 (R.symm 0 27 u37) (R.symmF u22); let u45 := R.transF2 (R.symm 3 27 u38) (R.symmF u44); let u46 := R.transF1 (R.symm 2 15 u39) (R.symmF u1); let u47 := R.transF2 (R.symm 5 15 u40) (R.symmF u46); let u48 := R.symm 17 4 (r4_4 hr9868 (R.symmF u19) (R.symmF u30) (R.symmF u42) (R.symmF u12) (R.symmF u6)); let u49 := of_f (fun u_h => c10236 u43 u41 u_h); let u50 := of_f (fun u_h => c10182 u45 u36 u_h); let u51 := R.transF2 (R.symm 4 17 u48) (R.symmF u34); let u52 := R.transF1 u49 u9; let u53 := R.transF2 (R.symm 5 11 u50) (R.symmF u52); hr9890 (R.symmF u6) u47 u53 u8 u51 (R.symmF u13)

theorem bad24_149 : ¬ PathGood 2 4 (codeToTourney 8 18082) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 18082 c
  have hm9832 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9908 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm10061 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm9868 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm9882 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm9959 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9829 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9854 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9949 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9927 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9991 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10119 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9865 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm9916 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm10036 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9861 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9914 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm10108 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9837 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9888 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm9984 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm9847 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9952 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm9989 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm9878 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm10049 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9903 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm10014 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9892 : R.eq 1 15 = false := R.symmF (hm2_of hnomono 6 0 2 rfl)
  have hm10120 : R.eq 15 27 = false := R.symmF (hm2_of hnomono 7 6 0 rfl)
  have hm10003 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10113 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9933 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm10000 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10042 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm10117 : R.eq 7 14 = false := hm2_of hnomono 1 4 5 rfl
  have hm9851 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm10002 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm10044 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9879 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10051 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm10091 : R.eq 10 15 = false := R.symmF (hm2_of hnomono 6 0 5 rfl)
  have hm10097 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9953 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm10028 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm10047 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hr9857 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 5 3 4 2 1 rfl
  have hr9942 : R.eq 19 6 = false → R.eq 19 10 = false → R.eq 19 12 = false → R.eq 6 10 = false → R.eq 6 12 = false → R.eq 10 12 = false → False := hr4_of hnorain 6 4 0 5 2 rfl
  have hr9957 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 12 = false → R.eq 19 14 = false → R.eq 19 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 7 6 4 5 2 rfl
  have hr9977 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 6 5 2 3 rfl
  have hr9982 : R.eq 19 6 = false → R.eq 19 1 = false → R.eq 19 2 = false → R.eq 6 1 = false → R.eq 6 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 6 4 0 2 1 rfl
  have hr9985 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 7 6 4 5 3 rfl
  have hr9995 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 6 = false → R.eq 18 9 = false → R.eq 18 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 7 6 3 4 0 rfl
  have hr10010 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 7 6 3 4 5 rfl
  have hr10011 : R.eq 17 5 = false → R.eq 17 9 = false → R.eq 17 6 = false → R.eq 5 9 = false → R.eq 5 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 6 2 3 4 0 rfl
  have hr10046 : R.eq 18 4 = false → R.eq 18 7 = false → R.eq 18 6 = false → R.eq 4 7 = false → R.eq 4 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 6 3 1 4 0 rfl
  have hr10050 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 4 2 1 0 rfl
  have hr10058 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 4 = false → R.eq 8 5 = false → R.eq 8 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 4 2 3 1 rfl
  have hr10071 : R.eq 27 15 = false → R.eq 27 1 = false → R.eq 27 2 = false → R.eq 15 1 = false → R.eq 15 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 7 6 0 2 1 rfl
  have hr10093 : R.eq 9 14 = false → R.eq 9 12 = false → R.eq 9 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 3 4 5 2 1 rfl
  have hr10111 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 7 6 5 3 4 rfl
  have hr10125 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 7 = false → R.eq 18 4 = false → R.eq 18 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 7 6 3 1 4 rfl
  have hr9897 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 7 = false → R.eq 20 11 = false → R.eq 20 7 = false → R.eq 11 7 = false → False := hr4_of hnorain 7 6 5 1 4 rfl
  have hr9891 : R.eq 27 15 = false → R.eq 27 10 = false → R.eq 27 13 = false → R.eq 15 10 = false → R.eq 15 13 = false → R.eq 10 13 = false → False := hr4_of hnorain 7 6 0 5 3 rfl
  have hr9971 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 10 = false → R.eq 18 3 = false → R.eq 18 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 7 6 3 0 5 rfl
  have c10135 : R.eq 2 9 = false → R.eq 2 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9908; let u2 := hm10061; hr9857 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10174 : R.eq 6 12 = false → R.eq 10 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm9882; let u2 := hm9959; hr9942 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c10184 : R.eq 12 19 = false → R.eq 12 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9854; let u2 := hm9949; hr9957 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10198 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9927; let u1 := hm9991; let u2 := hm10119; hr9977 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10201 : R.eq 1 19 = false → R.eq 2 6 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9916; let u2 := hm9959; hr9982 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10203 : R.eq 13 19 = false → R.eq 13 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9949; let u2 := hm10036; hr9985 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10209 : R.eq 6 18 = false → R.eq 6 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9861; let u1 := hm9914; let u2 := hm10108; hr9995 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10219 : R.eq 9 27 = false → R.eq 14 18 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9861; let u2 := hm10108; hr10010 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10220 : R.eq 5 6 = false → R.eq 6 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm9888; let u1 := hm9914; let u2 := hm9984; hr10011 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c10244 : R.eq 4 6 = false → R.eq 6 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9952; let u2 := hm9989; hr10046 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u2)
  have c10246 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm9878; let u1 := hm9908; let u2 := hm10049; hr10050 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10253 : R.eq 4 8 = false → R.eq 4 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9878; let u1 := hm9903; let u2 := hm10014; hr10058 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10264 : R.eq 1 27 = false → R.eq 2 15 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9892; let u2 := hm10120; hr10071 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10284 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9854; let u2 := hm10003; hr10093 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10298 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9991; let u1 := hm10061; let u2 := hm10113; hr10111 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10307 : R.eq 4 27 = false → R.eq 7 18 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9952; let u2 := hm10108; hr10125 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10312 : R.eq 14 27 = true → False := fun a0 => let u0 := hm9837; let u1 := hm9854; let u2 := hm9861; let u3 := hm9888; let u4 := hm9903; let u5 := hm9933; let u6 := hm9991; let u7 := hm10000; let u8 := hm10036; let u9 := hm10042; let u10 := hm10113; let u11 := hm10117; let u12 := hm10119; let u13 := R.transF1 (R.symm 14 27 a0) u8; let u14 := R.transF1 (R.symm 14 27 a0) u0; let u15 := R.transF1 (R.symm 14 27 a0) u11; let u16 := R.transF1 (R.symm 14 27 a0) u5; let u17 := R.transF1 (R.symm 14 27 a0) u1; let u18 := of_f (fun u_h => c10298 u_h u14 u13); let u19 := R.symm 20 7 (r4_4 hr9897 (R.symmF u6) (R.symmF u16) (R.symmF u15) (R.symmF u7) (R.symmF u9)); let u20 := R.transF1 (R.symm 9 20 u18) u3; let u21 := R.transF1 (R.symm 9 20 u18) (R.symmF u2); let u22 := R.transF2 (R.symm 7 20 u19) (R.symmF u21); let u23 := of_f (fun u_h => c10198 u20 u_h u17); let u24 := of_f (fun u_h => c10307 u_h u22 u15); R.transC u24 (R.symm 5 27 u23) u4
  have c10313 : R.eq 12 19 = true → R.eq 13 19 = true → False := fun a0 a1 => let u0 := hm9851; let u1 := hm9878; let u2 := hm9908; let u3 := hm9914; let u4 := hm10002; let u5 := hm10003; let u6 := hm10044; let u7 := hm10061; let u8 := hm10119; let u9 := R.transF1 (R.symm 12 19 a0) u5; let u10 := R.transF1 (R.symm 12 19 a0) u8; let u11 := R.transF1 a1 u1; let u12 := R.transF1 (R.symm 13 19 a1) u6; let u13 := R.transF1 a1 u9; let u14 := of_f (fun u_h => c10253 u_h u12 u10); let u15 := of_f (fun u_h => c10135 u_h u13 u11); let u16 := R.transF1 (R.symm 4 8 u14) u0; let u17 := R.transF2 (R.symm 2 9 u15) (R.symmF u3); let u18 := of_f (fun u_h => c10246 u16 u_h u9); let u19 := of_f (fun u_h => c10201 u_h u17 u9); R.transC u18 (R.symm 1 19 u19) u4
  have c10314 : R.eq 13 27 = false → False := fun a0 => let u0 := hm9879; let u1 := hm9882; let u2 := hm9914; let u3 := hm9916; let u4 := hm9959; let u5 := hm10003; let u6 := hm10036; let u7 := hm10051; let u8 := hm10091; let u9 := hm10097; let u10 := hm10119; let u11 := hm10120; let u12 := of_t (fun u_h => c10312 u_h); let u13 := of_f (fun u_h => c10203 u_h a0 u12); let u14 := of_t (fun u_h => c10313 u_h u13); let u15 := R.transF1 (R.symm 13 19 u13) u7; let u16 := of_f (fun u_h => c10184 u14 u_h u12); let u17 := of_f (fun u_h => c10174 u_h u15 u14); let u18 := R.transF1 (R.symm 12 27 u16) u1; let u19 := R.transF1 (R.symm 12 27 u16) u5; let u20 := R.transF2 (R.symm 12 27 u16) (R.symmF u9); let u21 := R.trans 6 12 27 u17 u16; let u22 := R.transF1 u17 u10; let u23 := R.transF2 (R.symm 6 12 u17) u20; let u24 := R.transF1 (R.symm 6 12 u17) (R.symmF u2); let u25 := R.symm 15 13 (r4_4 hr9891 (R.symmF u11) (R.symmF u18) (R.symmF a0) (R.symmF u8) u7); let u26 := R.transF1 (R.symm 6 27 u21) u3; let u27 := of_f (fun u_h => c10220 u22 u23 u_h); let u28 := R.transF1 (R.symm 13 15 u25) (R.symmF u6); let u29 := of_f (fun u_h => c10264 u26 u_h u19); let u30 := R.transF1 u27 u0; let u31 := R.transF2 (R.symm 2 15 u29) (R.symmF u28); c10284 u30 u31 u24
  exact let u0 := hm9868; let u1 := hm9953; let u2 := hm10028; let u3 := hm10044; let u4 := hm10047; let u5 := hm10051; let u6 := hm10061; let u7 := hm10108; let u8 := hm10117; let u9 := of_t (fun u_h => c10312 u_h); let u10 := of_f (fun u_h => c10314 u_h); let u11 := R.transF1 (R.symm 13 27 u10) u1; let u12 := R.transF1 (R.symm 13 27 u10) u5; let u13 := R.transF1 (R.symm 13 27 u10) u3; let u14 := R.transF1 (R.symm 13 27 u10) u6; let u15 := R.symm 18 10 (r4_4 hr9971 (R.symmF u7) (R.symmF u11) (R.symmF u12) (R.symmF u4) u2); let u16 := of_f (fun u_h => c10219 u14 u_h u9); let u17 := R.transF1 (R.symm 10 18 u15) u0; let u18 := R.transF1 (R.symm 14 18 u16) u8; let u19 := of_f (fun u_h => c10209 u17 u_h u14); let u20 := of_f (fun u_h => c10244 u_h u17 u18); R.transC u20 u19 u13

theorem bad24_150 : ¬ PathGood 2 4 (codeToTourney 8 17170) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 17170 c
  have hm9860 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm9891 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm9892 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm9884 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm9979 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm10008 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm9889 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9970 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm9989 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9905 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm10010 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm10045 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm9850 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm10054 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9831 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9887 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm9927 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9948 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm9938 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9836 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9855 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm10064 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9951 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm10053 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm9926 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm9876 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm9929 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm9957 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm9902 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9960 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10020 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm10081 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9854 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm10001 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm10025 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9961 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9966 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm10027 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm10069 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9849 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9968 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9856 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm9930 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm10068 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm10075 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm10011 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9903 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm9871 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10012 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hr9864 : R.eq 9 6 = false → R.eq 9 1 = false → R.eq 9 2 = false → R.eq 6 1 = false → R.eq 6 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 3 4 0 2 1 rfl
  have hr9915 : R.eq 4 5 = false → R.eq 4 8 = false → R.eq 4 6 = false → R.eq 5 8 = false → R.eq 5 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 1 3 2 4 0 rfl
  have hr9917 : R.eq 19 7 = false → R.eq 19 0 = false → R.eq 19 1 = false → R.eq 7 0 = false → R.eq 7 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 4 1 0 2 rfl
  have hr9918 : R.eq 8 14 = false → R.eq 8 11 = false → R.eq 8 4 = false → R.eq 14 11 = false → R.eq 14 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 2 4 5 1 3 rfl
  have hr9923 : R.eq 27 17 = false → R.eq 27 8 = false → R.eq 27 14 = false → R.eq 17 8 = false → R.eq 17 14 = false → R.eq 8 14 = false → False := hr4_of hnorain 7 6 2 4 5 rfl
  have hr9931 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 10 = false → R.eq 19 14 = false → R.eq 19 10 = false → R.eq 14 10 = false → False := hr4_of hnorain 7 6 4 5 0 rfl
  have hr9942 : R.eq 14 11 = false → R.eq 14 4 = false → R.eq 14 3 = false → R.eq 11 4 = false → R.eq 11 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 4 5 1 3 0 rfl
  have hr9955 : R.eq 19 6 = false → R.eq 19 1 = false → R.eq 19 2 = false → R.eq 6 1 = false → R.eq 6 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 6 4 0 2 1 rfl
  have hr9976 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 7 6 3 4 5 rfl
  have hr9988 : R.eq 10 1 = false → R.eq 10 2 = false → R.eq 10 4 = false → R.eq 1 2 = false → R.eq 1 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 5 0 2 1 3 rfl
  have hr10002 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr10005 : R.eq 2 4 = false → R.eq 2 9 = false → R.eq 2 14 = false → R.eq 4 9 = false → R.eq 4 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 2 1 3 4 5 rfl
  have hr10015 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 11 = false → R.eq 19 14 = false → R.eq 19 11 = false → R.eq 14 11 = false → False := hr4_of hnorain 7 6 4 5 1 rfl
  have hr10017 : R.eq 1 8 = false → R.eq 1 7 = false → R.eq 1 4 = false → R.eq 8 7 = false → R.eq 8 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 0 2 4 1 3 rfl
  have hr10019 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 8 = false → R.eq 20 12 = false → R.eq 20 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 7 6 5 2 4 rfl
  have hr10034 : R.eq 19 14 = false → R.eq 19 11 = false → R.eq 19 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 6 4 5 1 0 rfl
  have hr9877 : R.eq 4 9 = false → R.eq 4 6 = false → R.eq 4 1 = false → R.eq 9 6 = false → R.eq 9 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 1 3 4 0 2 rfl
  have hr10062 : R.eq 18 5 = false → R.eq 18 8 = false → R.eq 18 14 = false → R.eq 5 8 = false → R.eq 5 14 = false → R.eq 8 14 = false → False := hr4_of hnorain 6 3 2 4 5 rfl
  have hr10063 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 6 4 5 3 2 rfl
  have hr10066 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 1 = false → R.eq 16 0 = false → R.eq 16 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 7 6 1 0 2 rfl
  have hr10067 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 7 6 5 3 4 rfl
  have hr9908 : R.eq 11 4 = false → R.eq 11 3 = false → R.eq 11 1 = false → R.eq 4 3 = false → R.eq 4 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 5 1 3 0 2 rfl
  have hr9866 : R.eq 27 16 = false → R.eq 27 4 = false → R.eq 27 3 = false → R.eq 16 4 = false → R.eq 16 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 7 6 1 3 0 rfl
  have hr9886 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 5 3 2 1 rfl
  have hr9853 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 3 4 1 0 rfl
  have c10090 : R.eq 1 9 = false → R.eq 2 6 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9891; let u2 := hm9892; hr9864 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10105 : R.eq 4 6 = false → R.eq 5 6 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm9884; let u1 := hm9979; let u2 := hm10008; hr9915 u0 a2 a0 u1 a1 (R.symmF u2)
  have c10106 : R.eq 0 19 = false → R.eq 1 7 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm9889; let u1 := hm9970; let u2 := hm9989; hr9917 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10107 : R.eq 4 8 = false → R.eq 4 14 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm9905; let u1 := hm10010; let u2 := hm10045; hr9918 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c10110 : R.eq 8 27 = false → R.eq 14 17 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm10045; let u2 := hm10054; hr9923 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10113 : R.eq 10 19 = false → R.eq 10 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9887; let u2 := hm9927; hr9931 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10121 : R.eq 3 11 = false → R.eq 3 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9905; let u1 := hm9948; let u2 := hm10010; hr9942 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10129 : R.eq 1 19 = false → R.eq 2 6 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9892; let u2 := hm9938; hr9955 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10142 : R.eq 9 27 = false → R.eq 14 18 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9855; let u2 := hm10064; hr9976 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10151 : R.eq 1 4 = false → R.eq 2 10 = false → R.eq 4 10 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9951; let u2 := hm10053; hr9988 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c10163 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9889; let u1 := hm9927; let u2 := hm9989; hr10002 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10165 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9926; let u2 := hm9951; hr10005 u2 a0 a1 u1 a2 u0
  have c10170 : R.eq 11 19 = false → R.eq 11 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9905; let u2 := hm9927; hr10015 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10172 : R.eq 1 4 = false → R.eq 1 7 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm9876; let u1 := hm9929; let u2 := hm9957; hr10017 u0 a1 a0 (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c10174 : R.eq 8 20 = false → R.eq 8 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9902; let u1 := hm9960; let u2 := hm10020; hr10019 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10185 : R.eq 0 14 = false → R.eq 0 19 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9905; let u2 := hm10081; hr10034 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10200 : R.eq 1 4 = false → R.eq 1 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9891; let u1 := hm9892; let u2 := hm9926; let u3 := hm9951; let u4 := r4_1 hr9877 u2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1); let u5 := R.transF1 (R.symm 4 6 u4) u3; c10090 a1 u5 a2
  have c10207 : R.eq 5 14 = false → R.eq 8 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9979; let u2 := hm10045; hr10062 (R.symmF u0) (R.symmF a1) (R.symmF a2) u1 a0 u2
  have c10208 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm10001; let u2 := hm10025; hr10063 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10210 : R.eq 0 27 = false → R.eq 1 16 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9961; let u1 := hm9966; let u2 := hm9970; hr10066 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10211 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9960; let u1 := hm10027; let u2 := hm10069; hr10067 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10227 : R.eq 14 27 = true → False := fun a0 => let u0 := hm9836; let u1 := hm9849; let u2 := hm9855; let u3 := hm9884; let u4 := hm9926; let u5 := hm9968; let u6 := hm10001; let u7 := hm10010; let u8 := hm10020; let u9 := hm10045; let u10 := hm10064; let u11 := hm10069; let u12 := R.transF2 (R.symm 14 27 a0) (R.symmF u10); let u13 := R.transF1 (R.symm 14 27 a0) u6; let u14 := R.transF1 (R.symm 14 27 a0) u0; let u15 := R.transF1 (R.symm 14 27 a0) u1; let u16 := R.transF1 (R.symm 14 27 a0) u9; let u17 := of_f (fun u_h => c10211 u_h u14 u13); let u18 := of_f (fun u_h => c10174 u_h u16 u15); let u19 := R.transF1 (R.symm 9 20 u17) (R.symmF u2); let u20 := R.transF1 (R.symm 9 20 u17) u4; let u21 := R.transF2 (R.symm 8 20 u18) (R.symmF u19); let u22 := R.transF2 (R.symm 8 20 u18) (R.symmF u5); let u23 := R.transF1 u18 u20; let u24 := of_f (fun u_h => c10207 u_h u21 u12); let u25 := R.transF1 (R.symm 5 14 u24) u3; c10107 u23 u25 u22
  have c10229 : R.eq 1 19 = false → R.eq 11 19 = true → False := fun a0 a1 => let u0 := hm9854; let u1 := hm9856; let u2 := hm9891; let u3 := hm9892; let u4 := hm9926; let u5 := hm9927; let u6 := hm9929; let u7 := hm9930; let u8 := hm9948; let u9 := hm9951; let u10 := hm9970; let u11 := hm9989; let u12 := hm10010; let u13 := hm10064; let u14 := hm10068; let u15 := hm10075; let u16 := hm10081; let u17 := of_t (fun u_h => c10227 u_h); let u18 := R.transF1 a1 a0; let u19 := R.transF1 (R.symm 11 19 a1) u16; let u20 := of_f (fun u_h => c10106 u19 u_h a0); let u21 := R.transF2 (R.symm 1 7 u20) (R.symmF u6); let u22 := R.transF2 (R.symm 1 7 u20) u1; let u23 := r4_1 hr9877 u4 (R.symmF u21) (R.symmF u2) (R.symmF u22) (R.symmF u3); let u24 := R.transF1 (R.symm 4 6 u23) u9; let u25 := of_f (fun u_h => c10129 a0 u24 u_h); let u26 := R.transF1 (R.symm 2 19 u25) (R.symmF u14); let u27 := R.symm 11 3 (r4_1 hr9908 (R.symmF u12) (R.symmF u18) (R.symmF u8) (R.symmF u21) (R.symmF u15)); let u28 := R.trans 3 11 19 u27 a1; let u29 := of_f (fun u_h => c10200 u21 u22 u_h); let u30 := R.transF2 (R.symm 2 19 u25) u5; let u31 := R.transF1 (R.symm 3 19 u28) (R.symmF u7); let u32 := of_f (fun u_h => c10208 u_h u26 u31); let u33 := R.transF2 u32 u0; let u34 := of_f (fun u_h => c10142 u_h u33 u17); R.transC u29 u34 u30
  have c10230 : R.eq 11 19 = true → False := fun a0 => let u0 := hm9889; let u1 := hm9891; let u2 := hm9892; let u3 := hm9926; let u4 := hm9948; let u5 := hm10008; let u6 := hm10010; let u7 := hm10011; let u8 := hm10045; let u9 := hm10053; let u10 := hm10064; let u11 := hm10075; let u12 := of_t (fun u_h => c10227 u_h); let u13 := of_f (fun u_h => c10229 u_h a0); let u14 := R.transF1 (R.symm 1 19 u13) (R.symmF u9); let u15 := of_f (fun u_h => c10113 u14 u_h u12); let u16 := R.transF1 (R.symm 10 27 u15) u9; let u17 := R.transF1 (R.symm 11 19 a0) u6; let u18 := R.transF1 (R.symm 1 19 u13) (R.symmF u11); let u19 := R.transF2 (R.symm 1 19 u13) (R.symmF u17); let u20 := R.transF2 (R.symm 1 19 u13) (R.symmF u0); let u21 := R.transF1 a0 u18; let u22 := of_f (fun u_h => c10172 u19 u20 u_h); let u23 := R.transF2 (R.symm 4 8 u22) u8; let u24 := R.transF2 (R.symm 4 8 u22) (R.symmF u5); let u25 := R.symm 9 1 (r4_4 hr9877 u3 u24 (R.symmF u19) (R.symmF u1) (R.symmF u2)); let u26 := of_f (fun u_h => c10121 u21 u_h u23); let u27 := R.transF2 u25 u16; let u28 := of_f (fun u_h => c10142 u27 u_h u12); R.transC u26 u28 u7
  have c10238 : R.eq 10 19 = false → False := fun a0 => let u0 := hm9854; let u1 := hm9856; let u2 := hm9884; let u3 := hm9887; let u4 := hm9891; let u5 := hm9903; let u6 := hm9930; let u7 := hm9948; let u8 := hm9961; let u9 := hm9970; let u10 := hm10001; let u11 := hm10010; let u12 := hm10025; let u13 := hm10053; let u14 := hm10064; let u15 := hm10068; let u16 := hm10075; let u17 := hm10081; let u18 := of_t (fun u_h => c10227 u_h); let u19 := of_t (fun u_h => c10230 u_h); let u20 := of_f (fun u_h => c10170 u19 u_h u18); let u21 := R.transF1 (R.symm 11 27 u20) u17; let u22 := R.transF1 (R.symm 11 27 u20) u11; let u23 := of_f (fun u_h => c10113 a0 u_h u18); let u24 := R.transF1 (R.symm 10 27 u23) u13; let u25 := R.transF1 u23 u22; let u26 := of_f (fun u_h => c10210 u21 u_h u24); let u27 := R.transF1 (R.symm 1 16 u26) (R.symmF u16); let u28 := R.transF2 (R.symm 1 16 u26) (R.symmF u5); let u29 := R.symm 27 3 (r4_2 hr9866 (R.symmF u8) (R.symmF u22) (R.symmF u5) (R.symmF u27) (R.symmF u7)); let u30 := of_f (fun u_h => c10151 u28 u_h u25); let u31 := R.transF1 (R.symm 3 27 u29) (R.symmF u6); let u32 := R.trans 2 10 27 u30 u23; let u33 := R.transF2 (R.symm 2 10 u30) a0; let u34 := R.transF2 (R.symm 2 10 u30) u3; let u35 := R.transF2 (R.symm 2 27 u32) (R.symmF u31); let u36 := R.symm 14 5 (r4_1 hr9886 (R.symmF u10) (R.symmF u34) (R.symmF u12) (R.symmF u35) (R.symmF u15)); let u37 := R.transF2 u36 u0; let u38 := of_f (fun u_h => c10142 u_h u37 u18); let u39 := R.transF1 (R.symm 9 27 u38) u1; let u40 := of_f (fun u_h => c10163 u_h u21 u39); let u41 := R.transF1 (R.symm 5 14 u36) u2; let u42 := of_f (fun u_h => c10165 u_h u34 u41); let u43 := R.transF2 (R.symm 2 9 u42) (R.symmF u4); let u44 := of_f (fun u_h => c10129 u_h u43 u33); R.transC u40 (R.symm 1 19 u44) u9
  have c10246 : R.eq 0 19 = false → False := fun a0 => let u0 := hm9836; let u1 := hm9854; let u2 := hm9856; let u3 := hm9889; let u4 := hm9891; let u5 := hm9892; let u6 := hm9926; let u7 := hm9929; let u8 := hm9951; let u9 := hm9970; let u10 := hm9989; let u11 := hm10001; let u12 := hm10027; let u13 := hm10053; let u14 := hm10064; let u15 := hm10068; let u16 := hm10081; let u17 := of_t (fun u_h => c10227 u_h); let u18 := of_t (fun u_h => c10230 u_h); let u19 := of_f (fun u_h => c10170 u18 u_h u17); let u20 := R.transF1 (R.symm 11 27 u19) u16; let u21 := of_f (fun u_h => c10238 u_h); let u22 := R.transF1 (R.symm 10 19 u21) u13; let u23 := of_f (fun u_h => c10163 a0 u20 u_h); let u24 := of_f (fun u_h => c10106 a0 u_h u22); let u25 := of_f (fun u_h => c10185 u_h a0 u18); let u26 := R.transF1 (R.symm 7 27 u23) (R.symmF u2); let u27 := R.transF2 (R.symm 1 7 u24) (R.symmF u7); let u28 := R.transF2 (R.symm 1 7 u24) u2; let u29 := R.transF2 (R.symm 0 14 u25) (R.symmF u11); let u30 := R.transF2 (R.symm 0 14 u25) (R.symmF u0); let u31 := of_f (fun u_h => c10142 u26 u_h u17); let u32 := r4_1 hr9877 u6 (R.symmF u27) (R.symmF u4) (R.symmF u28) (R.symmF u5); let u33 := R.transF1 (R.symm 4 6 u32) u8; let u34 := of_f (fun u_h => c10129 u22 u33 u_h); let u35 := R.symm 13 7 (r4_1 hr9853 (R.symmF u12) (R.symmF u29) (R.symmF u2) (R.symmF u30) (R.symmF u10)); let u36 := R.transF1 u31 u1; let u37 := R.transF1 (R.symm 2 19 u34) (R.symmF u15); let u38 := R.transF2 u35 u3; c10208 u36 u37 u38
  exact let u0 := hm9871; let u1 := hm9891; let u2 := hm9951; let u3 := hm9979; let u4 := hm10008; let u5 := hm10010; let u6 := hm10012; let u7 := hm10045; let u8 := hm10053; let u9 := hm10054; let u10 := hm10068; let u11 := of_t (fun u_h => c10227 u_h); let u12 := of_t (fun u_h => c10230 u_h); let u13 := of_f (fun u_h => c10170 u12 u_h u11); let u14 := R.transF1 (R.symm 11 27 u13) u5; let u15 := of_f (fun u_h => c10238 u_h); let u16 := R.transF1 (R.symm 10 19 u15) u8; let u17 := of_f (fun u_h => c10246 u_h); let u18 := R.transF1 (R.symm 0 19 u17) (R.symmF u6); let u19 := of_f (fun u_h => c10129 u16 u_h u18); let u20 := R.transF2 (R.symm 2 6 u19) u1; let u21 := R.transF1 (R.symm 2 6 u19) (R.symmF u2); let u22 := R.transF1 (R.symm 2 6 u19) (R.symmF u10); let u23 := of_f (fun u_h => c10105 u21 u22 u_h); let u24 := R.transF2 u23 u14; let u25 := R.transF2 (R.symm 4 8 u23) u7; let u26 := of_f (fun u_h => c10110 u24 u_h u11); let u27 := of_f (fun u_h => c10165 u20 u_h u25); R.transC u27 u26 u0

theorem bad24_151 : ¬ PathGood 2 4 (codeToTourney 8 8913408) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 8913408 c
  have hm9830 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm9885 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9908 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm9878 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm9948 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm10075 : R.eq 23 25 = false := hm2_of hnomono 2 7 4 rfl
  have hm9899 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9983 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm10035 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm9855 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm9893 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9945 : R.eq 23 27 = false := hm2_of hnomono 2 7 6 rfl
  have hm9965 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10064 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10051 : R.eq 23 26 = false := hm2_of hnomono 2 7 5 rfl
  have hm9833 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9911 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9976 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10023 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10069 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9849 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm10015 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9968 : R.eq 17 23 = false := hm2_of hnomono 6 2 7 rfl
  have hm10065 : R.eq 12 23 = false := hm2_of hnomono 5 2 7 rfl
  have hm10072 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm10056 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm10017 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm10048 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9864 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm9884 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9898 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9937 : R.eq 8 23 = false := hm2_of hnomono 4 2 7 rfl
  have hm9975 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9997 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10042 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm10085 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9990 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm10010 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm10012 : R.eq 23 24 = false := hm2_of hnomono 2 7 3 rfl
  have hm9842 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9861 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9953 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm10034 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10066 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10068 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9866 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9966 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9973 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm10049 : R.eq 5 23 = false := hm2_of hnomono 3 2 7 rfl
  have hr9875 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 2 = false → R.eq 19 17 = false → R.eq 19 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 5 4 6 2 1 rfl
  have hr9922 : R.eq 23 25 = false → R.eq 23 19 = false → R.eq 23 20 = false → R.eq 25 19 = false → R.eq 25 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 2 7 4 6 5 rfl
  have hr9927 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 7 5 3 4 6 rfl
  have hr9938 : R.eq 26 14 = false → R.eq 26 19 = false → R.eq 26 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 7 5 4 6 3 rfl
  have hr9957 : R.eq 23 27 = false → R.eq 23 20 = false → R.eq 23 14 = false → R.eq 27 20 = false → R.eq 27 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 2 7 6 5 4 rfl
  have hr9960 : R.eq 23 26 = false → R.eq 23 14 = false → R.eq 23 19 = false → R.eq 26 14 = false → R.eq 26 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 2 7 5 4 6 rfl
  have hr9979 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 5 3 4 2 rfl
  have hr10003 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr10007 : R.eq 23 27 = false → R.eq 23 20 = false → R.eq 23 13 = false → R.eq 27 20 = false → R.eq 27 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 2 7 6 5 3 rfl
  have hr10014 : R.eq 26 13 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 5 3 1 0 rfl
  have hr10055 : R.eq 17 23 = false → R.eq 17 26 = false → R.eq 17 14 = false → R.eq 23 26 = false → R.eq 23 14 = false → R.eq 26 14 = false → False := hr4_of hnorain 6 2 7 5 4 rfl
  have hr10026 : R.eq 19 20 = false → R.eq 19 12 = false → R.eq 19 23 = false → R.eq 20 12 = false → R.eq 20 23 = false → R.eq 12 23 = false → False := hr4_of hnorain 4 6 5 2 7 rfl
  have hr10030 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10036 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr10045 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 6 5 3 4 2 rfl
  have hr10058 : R.eq 26 14 = false → R.eq 26 19 = false → R.eq 26 16 = false → R.eq 14 19 = false → R.eq 14 16 = false → R.eq 19 16 = false → False := hr4_of hnorain 7 5 4 6 1 rfl
  have hr10070 : R.eq 17 23 = false → R.eq 17 26 = false → R.eq 17 13 = false → R.eq 23 26 = false → R.eq 23 13 = false → R.eq 26 13 = false → False := hr4_of hnorain 6 2 7 5 3 rfl
  have hr10088 : R.eq 12 23 = false → R.eq 12 25 = false → R.eq 12 7 = false → R.eq 23 25 = false → R.eq 23 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 5 2 7 4 1 rfl
  have hr9850 : R.eq 14 8 = false → R.eq 14 23 = false → R.eq 14 27 = false → R.eq 8 23 = false → R.eq 8 27 = false → R.eq 23 27 = false → False := hr4_of hnorain 5 4 2 7 6 rfl
  have hr9845 : R.eq 17 23 = false → R.eq 17 26 = false → R.eq 17 11 = false → R.eq 23 26 = false → R.eq 23 11 = false → R.eq 26 11 = false → False := hr4_of hnorain 6 2 7 5 1 rfl
  have hr9860 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 3 4 1 0 rfl
  have hr9829 : R.eq 23 24 = false → R.eq 23 4 = false → R.eq 23 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 7 3 1 0 rfl
  have hr9843 : R.eq 8 23 = false → R.eq 8 27 = false → R.eq 8 20 = false → R.eq 23 27 = false → R.eq 23 20 = false → R.eq 27 20 = false → False := hr4_of hnorain 4 2 7 6 5 rfl
  have hr9907 : R.eq 13 5 = false → R.eq 13 2 = false → R.eq 13 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 3 2 1 0 rfl
  have hr9837 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have hr9834 : R.eq 19 18 = false → R.eq 19 5 = false → R.eq 19 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 6 3 2 1 rfl
  have c10095 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9885; let u2 := hm9908; hr9875 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10117 : R.eq 19 23 = false → R.eq 20 23 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9878; let u1 := hm9948; let u2 := hm10075; hr9922 u2 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u1
  have c10120 : R.eq 9 26 = false → R.eq 13 19 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9899; let u1 := hm9983; let u2 := hm10035; hr9927 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) a1 u1
  have c10123 : R.eq 14 18 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9855; let u2 := hm9893; hr9938 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c10135 : R.eq 14 23 = false → R.eq 20 23 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9945; let u1 := hm9965; let u2 := hm10064; hr9957 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c10137 : R.eq 14 23 = false → R.eq 19 23 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9893; let u2 := hm10051; hr9960 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c10148 : R.eq 8 13 = false → R.eq 8 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9899; let u2 := hm10035; hr9979 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10166 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9976; let u2 := hm10023; hr10003 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10170 : R.eq 13 23 = false → R.eq 20 23 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9945; let u1 := hm9965; let u2 := hm10069; hr10007 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c10173 : R.eq 0 13 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm9849; let u1 := hm9899; let u2 := hm10015; hr10014 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10174 : R.eq 14 17 = false → R.eq 14 23 = false → R.eq 19 23 = false → False := fun a0 a1 a2 => let u0 := hm9893; let u1 := hm9908; let u2 := hm9968; let u3 := hm10051; let u4 := of_f (fun u_h => c10137 a1 a2 u_h); let u5 := r4_1 hr10055 u2 (R.symmF a0) u3 (R.symmF a1) (R.symmF u0); R.transC u5 (R.symm 19 26 u4) u1
  have c10180 : R.eq 12 19 = false → R.eq 19 23 = false → R.eq 20 23 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9948; let u2 := hm10065; hr10026 u1 (R.symmF a0) a1 (R.symmF u0) a2 u2
  have c10184 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9965; let u1 := hm10064; let u2 := hm10072; hr10030 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10188 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9885; let u1 := hm10023; let u2 := hm10056; hr10036 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10195 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm10035; let u2 := hm10069; hr10045 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10200 : R.eq 14 17 = false → R.eq 17 26 = false → R.eq 14 23 = false → False := fun a0 a1 a2 => let u0 := hm9893; let u1 := hm9968; let u2 := hm10051; hr10055 u1 a1 (R.symmF a0) u2 (R.symmF a2) (R.symmF u0)
  have c10202 : R.eq 14 16 = false → R.eq 16 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9893; let u2 := hm10017; hr10058 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c10208 : R.eq 13 17 = false → R.eq 17 26 = false → R.eq 13 23 = false → False := fun a0 a1 a2 => let u0 := hm9899; let u1 := hm9968; let u2 := hm10051; hr10070 u1 a1 (R.symmF a0) u2 (R.symmF a2) (R.symmF u0)
  have c10222 : R.eq 7 12 = false → R.eq 7 23 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm10048; let u1 := hm10065; let u2 := hm10075; hr10088 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c10224 : R.eq 20 23 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9864; let u1 := hm9884; let u2 := hm9893; let u3 := hm9898; let u4 := hm9908; let u5 := hm9937; let u6 := hm9945; let u7 := hm9948; let u8 := hm9968; let u9 := hm9975; let u10 := hm9997; let u11 := hm10042; let u12 := hm10051; let u13 := hm10056; let u14 := hm10064; let u15 := hm10069; let u16 := hm10072; let u17 := hm10085; let u18 := R.transF1 (R.symm 20 23 a0) u7; let u19 := R.transF1 (R.symm 20 23 a0) u14; let u20 := R.transF1 (R.symm 20 23 a0) u15; let u21 := R.transF1 (R.symm 26 27 a1) u2; let u22 := r4_4 hr9850 (R.symmF u11) u19 u21 u5 u6; let u23 := of_f (fun u_h => c10174 u_h u19 u18); let u24 := of_f (fun u_h => c10137 u19 u18 u_h); let u25 := R.transF1 (R.symm 8 27 u22) u3; let u26 := R.transF1 (R.symm 14 17 u23) u11; let u27 := R.transF1 (R.symm 19 26 u24) u4; let u28 := of_f (fun u_h => c10208 u_h u27 u20); let u29 := R.transF1 u28 u26; let u30 := R.transF1 (R.symm 20 23 a0) u9; let u31 := R.transF1 a0 u5; let u32 := R.symm 17 11 (r4_2 hr9845 u8 u27 u12 (R.symmF u30) (R.symmF u1)); let u33 := of_f (fun u_h => c10195 u29 u31 u_h); let u34 := R.transF1 (R.symm 11 17 u32) u17; let u35 := R.transF1 (R.symm 9 20 u33) u0; let u36 := of_f (fun u_h => c10184 u35 u_h u21); let u37 := R.transF1 (R.symm 7 27 u36) u10; c10188 u34 u37 u25
  have c10225 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9830; let u1 := hm9849; let u2 := hm9864; let u3 := hm9885; let u4 := hm9893; let u5 := hm9899; let u6 := hm9908; let u7 := hm9911; let u8 := hm9948; let u9 := hm9965; let u10 := hm9968; let u11 := hm9976; let u12 := hm9990; let u13 := hm9997; let u14 := hm10010; let u15 := hm10012; let u16 := hm10015; let u17 := hm10023; let u18 := hm10035; let u19 := hm10048; let u20 := hm10064; let u21 := hm10065; let u22 := hm10069; let u23 := hm10072; let u24 := hm10075; let u25 := of_t (fun u_h => c10224 u_h a0); let u26 := R.transF1 (R.symm 26 27 a0) u4; let u27 := of_f (fun u_h => c10135 u_h u25 u26); let u28 := R.transF1 (R.symm 14 23 u27) (R.symmF u0); let u29 := R.transF2 (R.symm 14 23 u27) (R.symmF u10); let u30 := R.transF1 (R.symm 14 23 u27) u23; let u31 := of_f (fun u_h => c10117 u28 u25 u_h); let u32 := of_f (fun u_h => c10180 u_h u28 u25); let u33 := R.transF1 (R.symm 20 25 u31) u7; let u34 := R.transF1 u31 u19; let u35 := R.transF1 (R.symm 12 19 u32) u11; let u36 := of_f (fun u_h => c10222 u_h u30 u33); let u37 := of_f (fun u_h => c10184 u34 u_h u26); let u38 := of_f (fun u_h => c10095 u_h u35 u29); let u39 := R.transF1 (R.symm 7 12 u36) u13; let u40 := R.transF1 (R.symm 2 14 u38) u17; let u41 := R.transF2 (R.symm 2 14 u38) u20; let u42 := of_f (fun u_h => c10166 u39 u_h u41); let u43 := R.transF1 (R.symm 14 23 u27) u40; let u44 := R.transF2 (R.symm 0 20 u42) (R.symmF u22); let u45 := R.transF1 (R.symm 26 27 a0) u5; let u46 := R.transF2 (R.symm 7 27 u37) (R.symmF u45); let u47 := of_f (fun u_h => c10170 u_h u25 u45); let u48 := R.symm 9 0 (r4_4 hr9860 (R.symmF u18) (R.symmF u46) (R.symmF u44) (R.symmF u2) (R.symmF u13)); let u49 := R.transF1 (R.symm 13 23 u47) u16; let u50 := R.transF2 (R.symm 0 9 u48) u14; hr9829 u15 (R.symmF u49) (R.symmF u43) (R.symmF u12) (R.symmF u50) (R.symmF u1)
  have c10226 : R.eq 13 27 = false → R.eq 0 23 = false → R.eq 0 13 = false → R.eq 7 27 = true → R.eq 20 23 = false → False := fun a0 a1 a2 a3 a4 => let u0 := hm9849; let u1 := hm9864; let u2 := hm9990; let u3 := hm9997; let u4 := hm10010; let u5 := hm10012; let u6 := hm10015; let u7 := hm10035; let u8 := hm10069; let u9 := R.transF2 (R.symm 7 27 a3) (R.symmF a0); let u10 := of_f (fun u_h => c10170 u_h a4 a0); let u11 := R.symm 9 0 (r4_4 hr9860 (R.symmF u7) (R.symmF u9) (R.symmF a2) (R.symmF u1) (R.symmF u3)); let u12 := R.transF1 (R.symm 13 23 u10) u6; let u13 := R.transF2 (R.symm 0 9 u11) u4; hr9829 u5 (R.symmF u12) (R.symmF a1) (R.symmF u2) (R.symmF u13) (R.symmF u0)
  have c10227 : R.eq 20 23 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9830; let u1 := hm9842; let u2 := hm9849; let u3 := hm9861; let u4 := hm9885; let u5 := hm9898; let u6 := hm9908; let u7 := hm9911; let u8 := hm9937; let u9 := hm9945; let u10 := hm9948; let u11 := hm9953; let u12 := hm9965; let u13 := hm9968; let u14 := hm9976; let u15 := hm9997; let u16 := hm10015; let u17 := hm10023; let u18 := hm10034; let u19 := hm10048; let u20 := hm10064; let u21 := hm10065; let u22 := hm10066; let u23 := hm10068; let u24 := hm10069; let u25 := hm10072; let u26 := hm10075; let u27 := of_f (fun u_h => c10135 u_h a0 a1); let u28 := R.transF1 (R.symm 14 23 u27) (R.symmF u0); let u29 := R.transF2 (R.symm 14 23 u27) (R.symmF u13); let u30 := R.transF1 (R.symm 14 23 u27) u25; let u31 := of_f (fun u_h => c10117 u28 a0 u_h); let u32 := of_f (fun u_h => c10180 u_h u28 a0); let u33 := R.transF1 (R.symm 20 25 u31) u7; let u34 := R.transF1 u31 u11; let u35 := R.transF1 u31 u19; let u36 := R.transF1 (R.symm 12 19 u32) u14; let u37 := of_f (fun u_h => c10222 u_h u30 u33); let u38 := r4_1 hr9843 u8 u34 u9 (R.symmF a0) (R.symmF u12); let u39 := of_f (fun u_h => c10184 u35 u_h a1); let u40 := of_f (fun u_h => c10095 u_h u36 u29); let u41 := R.transF1 (R.symm 7 12 u37) u15; let u42 := R.transF1 (R.symm 8 27 u38) u5; let u43 := R.transF1 (R.symm 7 27 u39) u15; let u44 := R.transF1 (R.symm 2 14 u40) u17; let u45 := R.transF2 (R.symm 2 14 u40) u20; let u46 := of_f (fun u_h => c10166 u41 u_h u45); let u47 := R.transF1 (R.symm 14 23 u27) u44; let u48 := R.transF2 (R.symm 0 20 u46) (R.symmF u24); let u49 := of_f (fun u_h => c10226 u_h u47 u48 u39 a0); let u50 := R.transF1 u49 u42; let u51 := R.transF1 (R.symm 13 27 u49) u16; let u52 := R.symm 5 0 (r4_4 hr9907 (R.symmF u18) (R.symmF u50) (R.symmF u48) (R.symmF u23) (R.symmF u17)); let u53 := R.symm 18 0 (r4_4 hr9837 (R.symmF u22) (R.symmF u51) (R.symmF u43) (R.symmF u1) (R.symmF u2)); R.transC (R.symm 0 5 u52) u53 u3
  have c10228 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9908; let u1 := hm9937; let u2 := hm9945; let u3 := hm9948; let u4 := hm9983; let u5 := hm10035; let u6 := hm10042; let u7 := hm10051; let u8 := hm10064; let u9 := hm10069; let u10 := of_t (fun u_h => c10225 u_h); let u11 := of_f (fun u_h => c10227 u_h a0); let u12 := R.transF1 (R.symm 20 23 u11) u3; let u13 := R.transF1 (R.symm 20 23 u11) u8; let u14 := of_f (fun u_h => c10174 u_h u13 u12); let u15 := R.transF1 (R.symm 20 23 u11) u9; let u16 := of_f (fun u_h => c10137 u13 u12 u_h); let u17 := R.transF1 (R.symm 19 26 u16) u0; let u18 := r4_4 hr9850 (R.symmF u6) u13 a0 u1 u2; let u19 := R.transF1 (R.symm 14 17 u14) u6; let u20 := R.transF1 (R.symm 19 26 u16) u4; let u21 := of_f (fun u_h => c10208 u_h u17 u15); let u22 := R.transF2 (R.symm 8 27 u18) (R.symmF u10); let u23 := R.transF1 u21 u19; c10148 u23 u22 u20
  exact let u0 := hm9842; let u1 := hm9855; let u2 := hm9861; let u3 := hm9866; let u4 := hm9885; let u5 := hm9908; let u6 := hm9945; let u7 := hm9966; let u8 := hm9973; let u9 := hm9983; let u10 := hm10015; let u11 := hm10023; let u12 := hm10035; let u13 := hm10049; let u14 := hm10056; let u15 := hm10066; let u16 := hm10068; let u17 := of_f (fun u_h => c10228 u_h); let u18 := R.transF2 (R.symm 14 27 u17) (R.symmF u15); let u19 := R.transF2 (R.symm 14 27 u17) (R.symmF u6); let u20 := R.transF2 (R.symm 14 27 u17) (R.symmF u14); let u21 := R.transF2 (R.symm 14 27 u17) (R.symmF u7); let u22 := of_f (fun u_h => c10200 u20 u_h u19); let u23 := of_f (fun u_h => c10174 u20 u19 u_h); let u24 := R.transF1 (R.symm 17 26 u22) (R.symmF u5); let u25 := R.transF1 (R.symm 17 26 u22) u4; let u26 := R.transF1 u23 u13; let u27 := of_f (fun u_h => c10123 u18 u_h u24); let u28 := of_f (fun u_h => c10202 u21 u_h u24); let u29 := R.transF1 u27 u25; let u30 := R.transF1 (R.symm 18 26 u27) u0; let u31 := R.transF1 (R.symm 18 26 u27) u3; let u32 := R.transF1 (R.symm 16 26 u28) u8; let u33 := R.symm 19 2 (r4_2 hr9834 (R.symmF u1) (R.symmF u26) (R.symmF u2) (R.symmF u29) (R.symmF u16)); let u34 := of_f (fun u_h => c10120 u31 u_h u24); let u35 := of_f (fun u_h => c10173 u_h u32 u30); let u36 := R.transF1 (R.symm 2 19 u33) u11; R.transC u35 u34 u36

theorem bad24_152 : ¬ PathGood 2 4 (codeToTourney 8 17301504) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 17301504 c
  have hm9847 : R.eq 24 26 = false := hm2_of hnomono 3 7 5 rfl
  have hm9872 : R.eq 18 24 = false := hm2_of hnomono 6 3 7 rfl
  have hm9882 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9848 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm9836 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9915 : R.eq 24 27 = false := hm2_of hnomono 3 7 6 rfl
  have hm9974 : R.eq 9 24 = false := hm2_of hnomono 4 3 7 rfl
  have hm10001 : R.eq 10 26 = false := R.symmF (hm2_of hnomono 7 5 0 rfl)
  have hm9850 : R.eq 13 24 = false := hm2_of hnomono 5 3 7 rfl
  have hm9867 : R.eq 24 25 = false := hm2_of hnomono 3 7 4 rfl
  have hm9934 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9830 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm9895 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm9961 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm9943 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9980 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10021 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9863 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm9928 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm9845 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9886 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm10017 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9868 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9982 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm9853 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9876 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9896 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9913 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9948 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9949 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9987 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9994 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10020 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm10032 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9840 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9885 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9963 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10006 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm10008 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10024 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9933 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9871 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9944 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9946 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm10012 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm10018 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hr9856 : R.eq 18 24 = false → R.eq 18 26 = false → R.eq 18 14 = false → R.eq 24 26 = false → R.eq 24 14 = false → R.eq 26 14 = false → False := hr4_of hnorain 6 3 7 5 4 rfl
  have hr9866 : R.eq 19 18 = false → R.eq 19 24 = false → R.eq 19 26 = false → R.eq 18 24 = false → R.eq 18 26 = false → R.eq 24 26 = false → False := hr4_of hnorain 4 6 3 7 5 rfl
  have hr9873 : R.eq 14 9 = false → R.eq 14 24 = false → R.eq 14 27 = false → R.eq 9 24 = false → R.eq 9 27 = false → R.eq 24 27 = false → False := hr4_of hnorain 5 4 3 7 6 rfl
  have hr9874 : R.eq 9 24 = false → R.eq 9 26 = false → R.eq 9 10 = false → R.eq 24 26 = false → R.eq 24 10 = false → R.eq 26 10 = false → False := hr4_of hnorain 4 3 7 5 0 rfl
  have hr9899 : R.eq 18 24 = false → R.eq 18 26 = false → R.eq 18 10 = false → R.eq 24 26 = false → R.eq 24 10 = false → R.eq 26 10 = false → False := hr4_of hnorain 6 3 7 5 0 rfl
  have hr9903 : R.eq 13 24 = false → R.eq 13 25 = false → R.eq 13 8 = false → R.eq 24 25 = false → R.eq 24 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 5 3 7 4 2 rfl
  have hr9947 : R.eq 26 14 = false → R.eq 26 19 = false → R.eq 26 17 = false → R.eq 14 19 = false → R.eq 14 17 = false → R.eq 19 17 = false → False := hr4_of hnorain 7 5 4 6 2 rfl
  have hr9951 : R.eq 18 24 = false → R.eq 18 26 = false → R.eq 18 12 = false → R.eq 24 26 = false → R.eq 24 12 = false → R.eq 26 12 = false → False := hr4_of hnorain 6 3 7 5 2 rfl
  have hr9958 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 6 5 3 1 rfl
  have hr9960 : R.eq 24 25 = false → R.eq 24 19 = false → R.eq 24 20 = false → R.eq 25 19 = false → R.eq 25 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 3 7 4 6 5 rfl
  have hr9964 : R.eq 24 26 = false → R.eq 24 14 = false → R.eq 24 19 = false → R.eq 26 14 = false → R.eq 26 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 7 5 4 6 rfl
  have hr9979 : R.eq 26 13 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 5 3 1 0 rfl
  have hr9983 : R.eq 24 27 = false → R.eq 24 20 = false → R.eq 24 14 = false → R.eq 27 20 = false → R.eq 27 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 3 7 6 5 4 rfl
  have hr10009 : R.eq 18 24 = false → R.eq 18 26 = false → R.eq 18 11 = false → R.eq 24 26 = false → R.eq 24 11 = false → R.eq 26 11 = false → False := hr4_of hnorain 6 3 7 5 1 rfl
  have hr10011 : R.eq 26 14 = false → R.eq 26 19 = false → R.eq 26 16 = false → R.eq 14 19 = false → R.eq 14 16 = false → R.eq 19 16 = false → False := hr4_of hnorain 7 5 4 6 1 rfl
  have hr10028 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 24 = false → R.eq 20 13 = false → R.eq 20 24 = false → R.eq 13 24 = false → False := hr4_of hnorain 4 6 5 3 7 rfl
  have hr9839 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have hr9844 : R.eq 18 5 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 3 2 1 0 rfl
  have hr9842 : R.eq 13 24 = false → R.eq 13 25 = false → R.eq 13 7 = false → R.eq 24 25 = false → R.eq 24 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 5 3 7 4 1 rfl
  have hr9860 : R.eq 26 13 = false → R.eq 26 5 = false → R.eq 26 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 5 3 2 1 rfl
  have c10036 : R.eq 14 18 = false → R.eq 18 26 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9872; let u2 := hm9882; hr9856 u1 a1 (R.symmF a0) u0 (R.symmF a2) (R.symmF u2)
  have c10042 : R.eq 18 26 = false → R.eq 19 24 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9848; let u2 := hm9872; hr9866 (R.symmF u1) a1 a2 u2 a0 u0
  have c10045 : R.eq 9 27 = false → R.eq 14 24 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9915; let u2 := hm9974; hr9873 (R.symmF u0) a1 a2 u2 a0 u1
  have c10046 : R.eq 9 10 = false → R.eq 10 24 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9974; let u2 := hm10001; hr9874 u1 a2 a0 u0 (R.symmF a1) (R.symmF u2)
  have c10061 : R.eq 10 18 = false → R.eq 10 24 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9872; let u2 := hm10001; hr9899 u1 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u2)
  have c10064 : R.eq 8 13 = false → R.eq 8 24 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9867; let u2 := hm9934; hr9903 u0 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u2)
  have c10090 : R.eq 14 17 = false → R.eq 17 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9882; let u2 := hm9895; hr9947 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c10092 : R.eq 12 18 = false → R.eq 12 24 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9872; let u2 := hm9961; hr9951 u1 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u2)
  have c10099 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9943; let u1 := hm9980; let u2 := hm10021; hr9958 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10101 : R.eq 19 24 = false → R.eq 20 24 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9867; let u2 := hm9928; hr9960 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c10103 : R.eq 14 24 = false → R.eq 19 24 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9847; let u2 := hm9882; hr9964 u1 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u0
  have c10116 : R.eq 0 13 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm9886; let u2 := hm9980; hr9979 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10117 : R.eq 14 24 = false → R.eq 20 24 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9915; let u1 := hm9943; let u2 := hm10017; hr9983 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c10136 : R.eq 11 18 = false → R.eq 11 24 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9868; let u2 := hm9872; hr10009 u2 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u1)
  have c10137 : R.eq 14 16 = false → R.eq 16 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9882; let u2 := hm9982; hr10011 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c10145 : R.eq 13 19 = false → R.eq 19 24 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9928; let u2 := hm10021; hr10028 u1 (R.symmF a0) a1 (R.symmF u2) a2 u0
  have c10152 : R.eq 20 24 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9845; let u1 := hm9848; let u2 := hm9853; let u3 := hm9876; let u4 := hm9882; let u5 := hm9886; let u6 := hm9896; let u7 := hm9913; let u8 := hm9915; let u9 := hm9928; let u10 := hm9943; let u11 := hm9948; let u12 := hm9949; let u13 := hm9961; let u14 := hm9974; let u15 := hm9980; let u16 := hm9987; let u17 := hm9994; let u18 := hm10017; let u19 := hm10020; let u20 := hm10021; let u21 := hm10032; let u22 := R.transF1 (R.symm 20 24 a0) u9; let u23 := R.transF1 (R.symm 20 24 a0) u18; let u24 := R.transF1 (R.symm 26 27 a1) u4; let u25 := of_f (fun u_h => c10045 u_h u23 u24); let u26 := of_f (fun u_h => c10103 u23 u22 u_h); let u27 := R.transF1 (R.symm 19 26 u26) u1; let u28 := R.transF1 (R.symm 20 24 a0) u6; let u29 := R.transF1 (R.symm 20 24 a0) u11; let u30 := R.transF1 (R.symm 26 27 a1) u5; let u31 := R.transF1 (R.symm 9 27 u25) u3; let u32 := R.transF1 (R.symm 9 27 u25) u7; let u33 := of_f (fun u_h => c10092 u_h u28 u27); let u34 := of_f (fun u_h => c10136 u_h u29 u27); let u35 := R.symm 20 5 (r4_4 hr9839 (R.symmF u10) (R.symmF u30) (R.symmF u31) (R.symmF u20) (R.symmF u17)); let u36 := of_f (fun u_h => c10099 u_h u32 u30); let u37 := R.transF1 (R.symm 12 18 u33) u12; let u38 := R.transF1 (R.symm 11 18 u34) u21; let u39 := R.transF1 (R.symm 4 20 u36) u0; let u40 := R.symm 5 0 (r4_4 hr9844 (R.symmF u2) (R.symmF u37) (R.symmF u38) (R.symmF u19) (R.symmF u16)); R.transC u40 u35 u39
  have c10153 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9830; let u1 := hm9840; let u2 := hm9850; let u3 := hm9853; let u4 := hm9867; let u5 := hm9872; let u6 := hm9882; let u7 := hm9885; let u8 := hm9886; let u9 := hm9934; let u10 := hm9963; let u11 := hm9980; let u12 := hm9987; let u13 := hm9994; let u14 := hm10006; let u15 := hm10008; let u16 := hm10017; let u17 := hm10020; let u18 := hm10021; let u19 := hm10024; let u20 := of_t (fun u_h => c10152 u_h a0); let u21 := R.transF1 (R.symm 26 27 a0) u6; let u22 := of_f (fun u_h => c10117 u_h u20 u21); let u23 := R.transF1 (R.symm 14 24 u22) (R.symmF u0); let u24 := R.transF1 (R.symm 14 24 u22) u19; let u25 := R.transF1 (R.symm 14 24 u22) u14; let u26 := of_f (fun u_h => c10101 u23 u20 u_h); let u27 := of_f (fun u_h => c10145 u_h u23 u20); let u28 := R.transF1 (R.symm 20 25 u26) u18; let u29 := R.transF2 u27 u8; let u30 := of_f (fun u_h => c10064 u_h u25 u28); let u31 := R.symm 13 7 (r4_2 hr9842 u2 u28 u4 (R.symmF u24) (R.symmF u15)); let u32 := of_f (fun u_h => c10042 u_h u23 u29); let u33 := R.transF1 (R.symm 8 13 u30) u7; let u34 := R.transF1 (R.symm 7 13 u31) u10; let u35 := R.transF1 (R.symm 18 26 u32) u1; let u36 := R.transF1 (R.symm 18 26 u32) u3; let u37 := R.symm 26 2 (r4_2 hr9860 (R.symmF u8) (R.symmF u36) (R.symmF u13) (R.symmF u33) (R.symmF u17)); let u38 := of_f (fun u_h => c10116 u34 u_h u35); R.transC u38 (R.symm 2 26 u37) u12
  have c10154 : R.eq 20 24 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9830; let u1 := hm9840; let u2 := hm9850; let u3 := hm9853; let u4 := hm9867; let u5 := hm9872; let u6 := hm9885; let u7 := hm9886; let u8 := hm9934; let u9 := hm9963; let u10 := hm9980; let u11 := hm9987; let u12 := hm9994; let u13 := hm10006; let u14 := hm10008; let u15 := hm10017; let u16 := hm10020; let u17 := hm10021; let u18 := hm10024; let u19 := of_f (fun u_h => c10117 u_h a0 a1); let u20 := R.transF1 (R.symm 14 24 u19) (R.symmF u0); let u21 := R.transF1 (R.symm 14 24 u19) u18; let u22 := R.transF1 (R.symm 14 24 u19) u13; let u23 := of_f (fun u_h => c10101 u20 a0 u_h); let u24 := of_f (fun u_h => c10145 u_h u20 a0); let u25 := R.transF1 (R.symm 20 25 u23) u17; let u26 := R.transF2 u24 u7; let u27 := of_f (fun u_h => c10064 u_h u22 u25); let u28 := R.symm 13 7 (r4_2 hr9842 u2 u25 u4 (R.symmF u21) (R.symmF u14)); let u29 := of_f (fun u_h => c10042 u_h u20 u26); let u30 := R.transF1 (R.symm 18 26 u29) u1; let u31 := R.transF1 (R.symm 18 26 u29) u3; let u32 := R.transF1 (R.symm 8 13 u27) u6; let u33 := R.symm 26 2 (r4_2 hr9860 (R.symmF u7) (R.symmF u31) (R.symmF u12) (R.symmF u32) (R.symmF u16)); let u34 := R.transF1 (R.symm 7 13 u28) u9; let u35 := of_f (fun u_h => c10116 u34 u_h u30); R.transC u35 (R.symm 2 26 u33) u11
  have c10155 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9836; let u1 := hm9848; let u2 := hm9872; let u3 := hm9882; let u4 := hm9915; let u5 := hm9928; let u6 := hm9933; let u7 := hm9974; let u8 := hm10001; let u9 := hm10017; let u10 := of_t (fun u_h => c10153 u_h); let u11 := of_f (fun u_h => c10154 u_h a0); let u12 := R.transF1 (R.symm 20 24 u11) u6; let u13 := R.transF1 (R.symm 20 24 u11) u5; let u14 := R.transF1 (R.symm 20 24 u11) u9; let u15 := of_f (fun u_h => c10103 u14 u13 u_h); let u16 := R.transF1 (R.symm 19 26 u15) u1; let u17 := of_f (fun u_h => c10036 u_h u16 u14); let u18 := of_f (fun u_h => c10045 u_h u14 a0); let u19 := of_f (fun u_h => c10061 u_h u12 u16); let u20 := R.transF1 (R.symm 14 18 u17) u0; let u21 := R.transF2 (R.symm 9 27 u18) (R.symmF u10); let u22 := R.transF1 u19 u20; c10046 u22 u12 u21
  exact let u0 := hm9840; let u1 := hm9848; let u2 := hm9853; let u3 := hm9871; let u4 := hm9872; let u5 := hm9882; let u6 := hm9886; let u7 := hm9915; let u8 := hm9944; let u9 := hm9946; let u10 := hm9980; let u11 := hm9987; let u12 := hm9994; let u13 := hm10012; let u14 := hm10018; let u15 := hm10020; let u16 := of_f (fun u_h => c10155 u_h); let u17 := R.transF2 (R.symm 14 27 u16) (R.symmF u7); let u18 := R.transF2 (R.symm 14 27 u16) (R.symmF u14); let u19 := R.transF2 (R.symm 14 27 u16) (R.symmF u13); let u20 := R.transF2 (R.symm 14 27 u16) (R.symmF u8); let u21 := of_f (fun u_h => c10036 u18 u_h u17); let u22 := R.transF1 (R.symm 18 26 u21) (R.symmF u1); let u23 := R.transF1 (R.symm 18 26 u21) u0; let u24 := R.transF1 (R.symm 18 26 u21) u2; let u25 := of_f (fun u_h => c10090 u19 u_h u22); let u26 := of_f (fun u_h => c10137 u20 u_h u22); let u27 := R.transF1 (R.symm 17 26 u25) u3; let u28 := R.transF1 (R.symm 16 26 u26) u9; let u29 := R.symm 13 2 (r4_4 hr9860 (R.symmF u6) (R.symmF u24) (R.symmF u27) (R.symmF u12) (R.symmF u15)); let u30 := of_f (fun u_h => c10116 u_h u28 u23); R.transC u30 (R.symm 2 13 u29) u11

theorem bad24_153 : ¬ PathGood 2 4 (codeToTourney 8 17301536) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 17301536 c
  have hm9836 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9924 : R.eq 24 27 = false := hm2_of hnomono 3 7 6 rfl
  have hm9955 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9994 : R.eq 9 24 = false := hm2_of hnomono 4 3 7 rfl
  have hm10041 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9830 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm9846 : R.eq 24 26 = false := hm2_of hnomono 3 7 5 rfl
  have hm9847 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm9872 : R.eq 18 24 = false := hm2_of hnomono 6 3 7 rfl
  have hm9888 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm10023 : R.eq 10 26 = false := R.symmF (hm2_of hnomono 7 5 0 rfl)
  have hm9850 : R.eq 13 24 = false := hm2_of hnomono 5 3 7 rfl
  have hm9867 : R.eq 24 25 = false := hm2_of hnomono 3 7 4 rfl
  have hm10046 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9903 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm10050 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9925 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9936 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm9901 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm9976 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10001 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9863 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm9961 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10007 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9838 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hm9971 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm10027 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9942 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm10048 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9871 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10034 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9855 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9868 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9844 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9891 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9892 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9922 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9960 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9993 : R.eq 5 24 = false := hm2_of hnomono 2 3 7 rfl
  have hm10042 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10060 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9839 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9943 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9951 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm9979 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10029 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10047 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9956 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9958 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9981 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm10002 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm10006 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm10022 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hr9965 : R.eq 9 24 = false → R.eq 9 27 = false → R.eq 9 20 = false → R.eq 24 27 = false → R.eq 24 20 = false → R.eq 27 20 = false → False := hr4_of hnorain 4 3 7 6 5 rfl
  have hr10003 : R.eq 24 27 = false → R.eq 24 20 = false → R.eq 24 14 = false → R.eq 27 20 = false → R.eq 27 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 3 7 6 5 4 rfl
  have hr9894 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 24 = false → R.eq 19 18 = false → R.eq 19 24 = false → R.eq 18 24 = false → False := hr4_of hnorain 5 4 6 3 7 rfl
  have hr9927 : R.eq 26 14 = false → R.eq 26 19 = false → R.eq 26 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 7 5 4 6 3 rfl
  have hr9873 : R.eq 14 9 = false → R.eq 14 24 = false → R.eq 14 27 = false → R.eq 9 24 = false → R.eq 9 27 = false → R.eq 24 27 = false → False := hr4_of hnorain 5 4 3 7 6 rfl
  have hr9875 : R.eq 9 24 = false → R.eq 9 26 = false → R.eq 9 10 = false → R.eq 24 26 = false → R.eq 24 10 = false → R.eq 26 10 = false → False := hr4_of hnorain 4 3 7 5 0 rfl
  have hr9940 : R.eq 20 13 = false → R.eq 20 24 = false → R.eq 20 25 = false → R.eq 13 24 = false → R.eq 13 25 = false → R.eq 24 25 = false → False := hr4_of hnorain 6 5 3 7 4 rfl
  have hr9946 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 6 5 2 3 rfl
  have hr9952 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 6 5 3 0 rfl
  have hr9959 : R.eq 26 14 = false → R.eq 26 19 = false → R.eq 26 17 = false → R.eq 14 19 = false → R.eq 14 17 = false → R.eq 19 17 = false → False := hr4_of hnorain 7 5 4 6 2 rfl
  have hr9963 : R.eq 18 24 = false → R.eq 18 26 = false → R.eq 18 12 = false → R.eq 24 26 = false → R.eq 24 12 = false → R.eq 26 12 = false → False := hr4_of hnorain 6 3 7 5 2 rfl
  have hr9973 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 6 5 3 1 rfl
  have hr10054 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 24 = false → R.eq 20 13 = false → R.eq 20 24 = false → R.eq 13 24 = false → False := hr4_of hnorain 4 6 5 3 7 rfl
  have hr9980 : R.eq 24 26 = false → R.eq 24 14 = false → R.eq 24 19 = false → R.eq 26 14 = false → R.eq 26 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 7 5 4 6 rfl
  have hr9985 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr9988 : R.eq 18 24 = false → R.eq 18 25 = false → R.eq 18 6 = false → R.eq 24 25 = false → R.eq 24 6 = false → R.eq 25 6 = false → False := hr4_of hnorain 6 3 7 4 0 rfl
  have hr9992 : R.eq 26 12 = false → R.eq 26 2 = false → R.eq 26 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 5 2 1 0 rfl
  have hr9997 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr10004 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 10 = false → R.eq 19 20 = false → R.eq 19 10 = false → R.eq 20 10 = false → False := hr4_of hnorain 7 4 6 5 0 rfl
  have hr10013 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10015 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr10020 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 7 6 5 4 0 rfl
  have hr10032 : R.eq 18 24 = false → R.eq 18 26 = false → R.eq 18 11 = false → R.eq 24 26 = false → R.eq 24 11 = false → R.eq 26 11 = false → False := hr4_of hnorain 6 3 7 5 1 rfl
  have hr9934 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 6 5 4 2 rfl
  have hr9837 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have hr9851 : R.eq 9 24 = false → R.eq 9 27 = false → R.eq 9 16 = false → R.eq 24 27 = false → R.eq 24 16 = false → R.eq 27 16 = false → False := hr4_of hnorain 4 3 7 6 1 rfl
  have hr9906 : R.eq 9 24 = false → R.eq 9 27 = false → R.eq 9 17 = false → R.eq 24 27 = false → R.eq 24 17 = false → R.eq 27 17 = false → False := hr4_of hnorain 4 3 7 6 2 rfl
  have hr9935 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr9969 : R.eq 26 12 = false → R.eq 26 5 = false → R.eq 26 3 = false → R.eq 12 5 = false → R.eq 12 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 7 5 2 3 0 rfl
  have c10063 : R.eq 9 20 = false → R.eq 14 24 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9924; let u2 := hm9955; let u3 := hm9994; let u4 := hm10041; let u5 := r4_1 hr9965 u3 a0 u1 (R.symmF a2) (R.symmF u2); let u6 := R.symm 27 14 (r4_4 hr10003 u1 (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF u4)); R.transC u5 (R.symm 14 27 u6) u0
  have c10065 : R.eq 14 18 = false → R.eq 18 26 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9846; let u2 := hm9847; let u3 := hm9872; let u4 := hm9888; let u5 := r4_4 hr9894 u0 a0 a2 (R.symmF u2) u3; let u6 := R.transF2 (R.symm 19 24 u5) u1; hr9927 (R.symmF u4) (R.symmF u6) (R.symmF a1) u0 a0 (R.symmF u2)
  have c10073 : R.eq 9 27 = false → R.eq 14 24 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9924; let u2 := hm9994; hr9873 (R.symmF u0) a1 a2 u2 a0 u1
  have c10074 : R.eq 9 10 = false → R.eq 10 24 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9994; let u2 := hm10023; hr9875 u1 a2 a0 u0 (R.symmF a1) (R.symmF u2)
  have c10084 : R.eq 14 18 = false → R.eq 14 24 = false → R.eq 19 24 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9847; let u2 := hm9872; hr9894 u0 a0 a1 (R.symmF u1) a2 u2
  have c10116 : R.eq 13 25 = false → R.eq 20 24 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9867; let u2 := hm10046; hr9940 (R.symmF u2) a1 a2 u0 a0 u1
  have c10119 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9903; let u1 := hm9955; let u2 := hm10050; hr9946 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10123 : R.eq 3 19 = false → R.eq 3 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm9925; let u1 := hm9936; let u2 := hm10046; hr9952 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10126 : R.eq 14 17 = false → R.eq 17 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9888; let u2 := hm9901; hr9959 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c10128 : R.eq 12 18 = false → R.eq 12 24 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9872; let u2 := hm9976; hr9963 u1 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u2)
  have c10130 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9924; let u1 := hm9955; let u2 := hm9994; hr9965 u2 a1 a0 u0 (R.symmF a2) (R.symmF u1)
  have c10136 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9955; let u1 := hm10001; let u2 := hm10046; hr9973 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10138 : R.eq 19 24 = false → R.eq 20 24 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9863; let u2 := hm9936; let u3 := hm10046; let u4 := of_f (fun u_h => c10116 u_h a1 a2); let u5 := R.transF2 (R.symm 13 25 u4) (R.symmF u1); hr10054 u2 (R.symmF u5) a0 (R.symmF u3) a1 u0
  have c10141 : R.eq 14 24 = false → R.eq 19 24 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9846; let u2 := hm9888; hr9980 u1 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u0
  have c10145 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9903; let u1 := hm9961; let u2 := hm10007; hr9985 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10148 : R.eq 6 18 = false → R.eq 6 24 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9838; let u1 := hm9867; let u2 := hm9872; hr9988 u2 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u0)
  have c10152 : R.eq 0 12 = false → R.eq 0 26 = false → R.eq 2 26 = false → False := fun a0 a1 a2 => let u0 := hm9961; let u1 := hm9976; let u2 := hm10007; hr9992 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10155 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9971; let u1 := hm10027; let u2 := hm10041; hr9997 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10158 : R.eq 14 24 = false → R.eq 20 24 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9924; let u1 := hm9955; let u2 := hm10041; hr10003 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c10159 : R.eq 10 19 = false → R.eq 10 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9936; let u2 := hm9942; hr10004 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u2)
  have c10166 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9955; let u1 := hm10041; let u2 := hm10048; hr10013 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10168 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9871; let u1 := hm10007; let u2 := hm10034; hr10015 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10173 : R.eq 6 20 = false → R.eq 6 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9955; let u2 := hm10041; hr10020 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10180 : R.eq 11 18 = false → R.eq 11 24 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9868; let u2 := hm9872; hr10032 u2 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u1)
  have c10202 : R.eq 20 24 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9844; let u1 := hm9888; let u2 := hm9891; let u3 := hm9892; let u4 := hm9903; let u5 := hm9922; let u6 := hm9924; let u7 := hm9955; let u8 := hm9960; let u9 := hm9976; let u10 := hm9993; let u11 := hm9994; let u12 := hm10001; let u13 := hm10007; let u14 := hm10027; let u15 := hm10041; let u16 := hm10042; let u17 := hm10046; let u18 := hm10050; let u19 := hm10060; let u20 := R.transF1 (R.symm 20 24 a0) u15; let u21 := R.transF1 (R.symm 26 27 a1) u1; let u22 := of_f (fun u_h => c10073 u_h u20 u21); let u23 := R.transF1 (R.symm 9 27 u22) u5; let u24 := R.transF1 (R.symm 20 24 a0) u4; let u25 := R.transF1 (R.symm 20 24 a0) u8; let u26 := R.transF1 a0 u10; let u27 := R.transF1 a1 u16; let u28 := R.transF1 (R.symm 26 27 a1) u3; let u29 := R.transF1 (R.symm 26 27 a1) u9; let u30 := of_f (fun u_h => c10180 u_h u25 u27); let u31 := of_f (fun u_h => c10128 u_h u24 u27); let u32 := of_f (fun u_h => c10136 u_h u23 u28); let u33 := of_f (fun u_h => c10119 u26 u_h u29); let u34 := R.transF1 (R.symm 11 18 u30) u19; let u35 := R.transF1 u31 u34; let u36 := R.transF1 (R.symm 4 20 u32) u0; let u37 := R.transF2 (R.symm 5 27 u33) (R.symmF u21); let u38 := of_f (fun u_h => c10155 u37 u26 u_h); let u39 := of_f (fun u_h => c10145 u35 u36 u_h); R.transC u39 (R.symm 8 20 u38) u2
  have c10203 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9830; let u1 := hm9838; let u2 := hm9839; let u3 := hm9844; let u4 := hm9855; let u5 := hm9888; let u6 := hm9891; let u7 := hm9922; let u8 := hm9943; let u9 := hm9951; let u10 := hm9955; let u11 := hm9979; let u12 := hm9993; let u13 := hm9994; let u14 := hm10027; let u15 := hm10029; let u16 := hm10034; let u17 := hm10041; let u18 := hm10042; let u19 := hm10047; let u20 := hm10048; let u21 := of_t (fun u_h => c10202 u_h a0); let u22 := R.transF1 (R.symm 26 27 a0) u5; let u23 := of_f (fun u_h => c10158 u_h u21 u22); let u24 := R.transF1 (R.symm 14 24 u23) u4; let u25 := R.transF1 (R.symm 14 24 u23) (R.symmF u0); let u26 := R.transF1 u23 u12; let u27 := of_f (fun u_h => c10138 u25 u21 u_h); let u28 := R.transF1 u27 u1; let u29 := R.transF1 u27 u19; let u30 := R.transF1 u27 u15; let u31 := R.transF1 u27 u8; let u32 := of_f (fun u_h => c10173 u28 u_h u22); let u33 := of_f (fun u_h => c10130 u29 u_h u21); let u34 := of_f (fun u_h => c10166 u30 u_h u22); let u35 := R.symm 27 8 (r4_2 hr9934 (R.symmF u10) (R.symmF u22) (R.symmF u17) (R.symmF u31) (R.symmF u14)); let u36 := of_f (fun u_h => c10155 u26 u_h u31); let u37 := R.transF2 (R.symm 6 27 u32) (R.symmF u18); let u38 := R.transF1 (R.symm 9 27 u33) u7; let u39 := R.transF1 (R.symm 7 27 u34) u11; let u40 := R.transF1 (R.symm 8 27 u35) u6; let u41 := R.trans 5 20 25 u36 u27; let u42 := of_f (fun u_h => c10148 u37 u24 u_h); let u43 := R.symm 18 0 (r4_4 hr9837 (R.symmF u18) (R.symmF u38) (R.symmF u39) (R.symmF u2) (R.symmF u3)); let u44 := of_f (fun u_h => c10168 u_h u39 u40); let u45 := R.transF1 (R.symm 5 25 u41) (R.symmF u9); let u46 := R.transF1 u42 u45; R.transC (R.symm 0 17 u44) u43 u46
  have c10204 : R.eq 20 25 = true → R.eq 20 24 = false → False := fun a0 a1 => let u0 := hm9836; let u1 := hm9838; let u2 := hm9839; let u3 := hm9844; let u4 := hm9855; let u5 := hm9891; let u6 := hm9922; let u7 := hm9943; let u8 := hm9951; let u9 := hm9955; let u10 := hm9979; let u11 := hm9993; let u12 := hm9994; let u13 := hm10027; let u14 := hm10029; let u15 := hm10034; let u16 := hm10041; let u17 := hm10042; let u18 := hm10047; let u19 := hm10048; let u20 := R.transF1 a0 u1; let u21 := R.transF1 a0 u18; let u22 := of_f (fun u_h => c10063 u21 u_h a1); let u23 := R.transF1 a0 u14; let u24 := R.transF1 a0 u7; let u25 := of_f (fun u_h => c10130 u21 u_h a1); let u26 := R.transF1 (R.symm 9 27 u25) (R.symmF u0); let u27 := R.transF1 (R.symm 14 24 u22) u4; let u28 := R.transF1 u22 u11; let u29 := R.transF1 (R.symm 9 27 u25) u6; let u30 := of_f (fun u_h => c10173 u20 u_h u26); let u31 := of_f (fun u_h => c10166 u23 u_h u26); let u32 := R.symm 27 8 (r4_2 hr9934 (R.symmF u9) (R.symmF u26) (R.symmF u16) (R.symmF u24) (R.symmF u13)); let u33 := of_f (fun u_h => c10155 u28 u_h u24); let u34 := R.transF2 (R.symm 6 27 u30) (R.symmF u17); let u35 := R.transF1 (R.symm 7 27 u31) u10; let u36 := R.transF1 (R.symm 8 27 u32) u5; let u37 := R.trans 5 20 25 u33 a0; let u38 := of_f (fun u_h => c10148 u34 u27 u_h); let u39 := R.symm 18 0 (r4_4 hr9837 (R.symmF u17) (R.symmF u29) (R.symmF u35) (R.symmF u2) (R.symmF u3)); let u40 := of_f (fun u_h => c10168 u_h u35 u36); let u41 := R.transF1 (R.symm 5 25 u37) (R.symmF u8); let u42 := R.transF1 u38 u41; R.transC (R.symm 0 17 u40) u39 u42
  have c10205 : R.eq 20 25 = false → R.eq 20 24 = false → False := fun a0 a1 => let u0 := hm9830; let u1 := hm9836; let u2 := hm9844; let u3 := hm9846; let u4 := hm9863; let u5 := hm9871; let u6 := hm9872; let u7 := hm9888; let u8 := hm9901; let u9 := hm9922; let u10 := hm9924; let u11 := hm9936; let u12 := hm9951; let u13 := hm9956; let u14 := hm9958; let u15 := hm9976; let u16 := hm9981; let u17 := hm9994; let u18 := hm10001; let u19 := hm10002; let u20 := hm10006; let u21 := hm10007; let u22 := hm10022; let u23 := hm10034; let u24 := hm10041; let u25 := hm10042; let u26 := hm10046; let u27 := hm10050; let u28 := of_f (fun u_h => c10116 u_h a1 a0); let u29 := of_f (fun u_h => c10138 u_h a1 a0); let u30 := R.transF2 (R.symm 13 25 u28) (R.symmF u4); let u31 := R.transF2 (R.symm 19 24 u29) u3; let u32 := R.transF1 (R.symm 19 24 u29) u0; let u33 := R.transF1 (R.symm 19 24 u29) u19; let u34 := R.transF1 (R.symm 19 24 u29) u8; let u35 := of_f (fun u_h => c10158 u32 a1 u_h); let u36 := of_f (fun u_h => c10063 u_h u32 a1); let u37 := R.transF2 (R.symm 14 27 u35) (R.symmF u25); let u38 := R.transF1 (R.symm 14 27 u35) u1; let u39 := R.transF2 (R.symm 14 27 u35) (R.symmF u23); let u40 := R.transF1 (R.symm 9 20 u36) u22; let u41 := R.transF1 (R.symm 9 20 u36) u9; let u42 := of_f (fun u_h => c10065 u37 u_h u32); let u43 := r4_2 hr9851 u17 u38 u10 (R.symmF u33) (R.symmF u13); let u44 := r4_2 hr9906 u17 u38 u10 (R.symmF u34) (R.symmF u23); let u45 := of_f (fun u_h => c10126 u39 u_h u31); let u46 := of_f (fun u_h => c10123 u_h u40 u30); let u47 := R.symm 19 4 (r4_2 hr9935 u11 (R.symmF u30) (R.symmF u26) (R.symmF u41) (R.symmF u18)); let u48 := R.transF1 (R.symm 18 26 u42) u20; let u49 := R.transF1 u43 u14; let u50 := R.transF1 (R.symm 9 17 u44) u49; let u51 := R.transF1 (R.symm 17 26 u45) u50; let u52 := R.transF1 (R.symm 17 26 u45) u5; let u53 := R.transF1 (R.symm 17 26 u45) u12; let u54 := R.transF1 (R.symm 4 19 u47) u2; let u55 := R.symm 12 3 (r4_4 hr9969 (R.symmF u15) (R.symmF u53) (R.symmF u48) (R.symmF u27) (R.symmF u16)); let u56 := of_f (fun u_h => c10152 u_h u51 u52); let u57 := R.transF1 u46 u54; R.transC u56 (R.symm 3 12 u55) u57
  have c10206 : R.eq 20 24 = false → False := fun a0 => let u0 := of_t (fun u_h => c10204 u_h a0); c10205 u0 a0
  exact let u0 := hm9867; let u1 := hm9924; let u2 := hm9936; let u3 := hm9942; let u4 := hm9994; let u5 := hm10023; let u6 := hm10041; let u7 := hm10042; let u8 := hm10047; let u9 := of_t (fun u_h => c10203 u_h); let u10 := of_f (fun u_h => c10206 u_h); let u11 := R.transF2 (R.symm 20 24 u10) u0; let u12 := R.transF1 (R.symm 20 24 u10) u3; let u13 := R.transF1 (R.symm 20 24 u10) u2; let u14 := R.transF1 (R.symm 20 24 u10) u6; let u15 := of_f (fun u_h => c10141 u14 u13 u_h); let u16 := of_f (fun u_h => c10084 u_h u14 u13); let u17 := R.transF1 u15 u5; let u18 := R.transF2 (R.symm 14 18 u16) u7; let u19 := of_f (fun u_h => c10159 u17 u_h u11); let u20 := of_f (fun u_h => c10073 u_h u14 u18); let u21 := R.transF1 u19 u8; let u22 := R.transF2 (R.symm 9 27 u20) (R.symmF u9); c10074 u21 u12 u22

theorem bad24_154 : ¬ PathGood 2 4 (codeToTourney 8 17301760) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 17301760 c
  have hm9852 : R.eq 24 26 = false := hm2_of hnomono 3 7 5 rfl
  have hm9880 : R.eq 18 24 = false := hm2_of hnomono 6 3 7 rfl
  have hm9895 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9853 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm9840 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9934 : R.eq 24 27 = false := hm2_of hnomono 3 7 6 rfl
  have hm10012 : R.eq 9 24 = false := hm2_of hnomono 4 3 7 rfl
  have hm9835 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9995 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10037 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9859 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9990 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm10066 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9831 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm9912 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm9871 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm9875 : R.eq 24 25 = false := hm2_of hnomono 3 7 4 rfl
  have hm9949 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm9849 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9900 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm10021 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9968 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10065 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10023 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm9856 : R.eq 13 24 = false := hm2_of hnomono 5 3 7 rfl
  have hm10069 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm10040 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9878 : R.eq 8 19 = false := hm2_of hnomono 2 4 6 rfl
  have hm9887 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9913 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9844 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9938 : R.eq 8 23 = false := R.symmF (hm2_of hnomono 7 2 4 rfl)
  have hm9956 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm9997 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10016 : R.eq 23 24 = false := R.symmF (hm2_of hnomono 3 7 2 rfl)
  have hm10029 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10054 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10068 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm10073 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9879 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9969 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9972 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm10059 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hr9862 : R.eq 18 24 = false → R.eq 18 26 = false → R.eq 18 14 = false → R.eq 24 26 = false → R.eq 24 14 = false → R.eq 26 14 = false → False := hr4_of hnorain 6 3 7 5 4 rfl
  have hr9874 : R.eq 19 18 = false → R.eq 19 24 = false → R.eq 19 26 = false → R.eq 18 24 = false → R.eq 18 26 = false → R.eq 24 26 = false → False := hr4_of hnorain 4 6 3 7 5 rfl
  have hr9883 : R.eq 14 9 = false → R.eq 14 24 = false → R.eq 14 27 = false → R.eq 9 24 = false → R.eq 9 27 = false → R.eq 24 27 = false → False := hr4_of hnorain 5 4 3 7 6 rfl
  have hr9888 : R.eq 26 12 = false → R.eq 26 8 = false → R.eq 26 9 = false → R.eq 12 8 = false → R.eq 12 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 7 5 2 4 3 rfl
  have hr9908 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 7 6 3 2 4 rfl
  have hr9945 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have hr9974 : R.eq 26 14 = false → R.eq 26 19 = false → R.eq 26 17 = false → R.eq 14 19 = false → R.eq 14 17 = false → R.eq 19 17 = false → False := hr4_of hnorain 7 5 4 6 2 rfl
  have hr9982 : R.eq 18 24 = false → R.eq 18 26 = false → R.eq 18 12 = false → R.eq 24 26 = false → R.eq 24 12 = false → R.eq 26 12 = false → False := hr4_of hnorain 6 3 7 5 2 rfl
  have hr9994 : R.eq 24 25 = false → R.eq 24 19 = false → R.eq 24 20 = false → R.eq 25 19 = false → R.eq 25 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 3 7 4 6 5 rfl
  have hr9998 : R.eq 24 26 = false → R.eq 24 14 = false → R.eq 24 19 = false → R.eq 26 14 = false → R.eq 26 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 7 5 4 6 rfl
  have hr10020 : R.eq 26 13 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 5 3 1 0 rfl
  have hr10024 : R.eq 24 27 = false → R.eq 24 20 = false → R.eq 24 14 = false → R.eq 27 20 = false → R.eq 27 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 3 7 6 5 4 rfl
  have hr10058 : R.eq 26 14 = false → R.eq 26 19 = false → R.eq 26 16 = false → R.eq 14 19 = false → R.eq 14 16 = false → R.eq 19 16 = false → False := hr4_of hnorain 7 5 4 6 1 rfl
  have hr10078 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 24 = false → R.eq 20 13 = false → R.eq 20 24 = false → R.eq 13 24 = false → False := hr4_of hnorain 4 6 5 3 7 rfl
  have hr10085 : R.eq 26 13 = false → R.eq 26 5 = false → R.eq 26 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 7 5 3 2 4 rfl
  have hr9846 : R.eq 13 24 = false → R.eq 13 25 = false → R.eq 13 7 = false → R.eq 24 25 = false → R.eq 24 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 5 3 7 4 1 rfl
  have hr9901 : R.eq 24 23 = false → R.eq 24 2 = false → R.eq 24 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 3 7 2 1 0 rfl
  have hr9867 : R.eq 26 13 = false → R.eq 26 5 = false → R.eq 26 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 5 3 2 1 rfl
  have c10089 : R.eq 14 18 = false → R.eq 18 26 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9880; let u2 := hm9895; hr9862 u1 a1 (R.symmF a0) u0 (R.symmF a2) (R.symmF u2)
  have c10096 : R.eq 18 26 = false → R.eq 19 24 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9853; let u2 := hm9880; hr9874 (R.symmF u1) a1 a2 u2 a0 u0
  have c10099 : R.eq 9 27 = false → R.eq 14 24 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm9934; let u2 := hm10012; hr9883 (R.symmF u0) a1 a2 u2 a0 u1
  have c10103 : R.eq 8 26 = false → R.eq 9 12 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9995; let u2 := hm10037; hr9888 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10119 : R.eq 5 27 = false → R.eq 8 18 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9990; let u2 := hm10066; hr9908 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10144 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9853; let u2 := hm9859; hr9945 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10162 : R.eq 14 17 = false → R.eq 17 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9895; let u2 := hm9912; hr9974 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c10167 : R.eq 12 18 = false → R.eq 12 24 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9880; let u2 := hm9995; hr9982 u1 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u2)
  have c10178 : R.eq 19 24 = false → R.eq 20 24 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9871; let u1 := hm9875; let u2 := hm9949; hr9994 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c10180 : R.eq 14 24 = false → R.eq 19 24 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9852; let u2 := hm9895; hr9998 u1 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u0
  have c10199 : R.eq 0 13 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm9849; let u1 := hm9900; let u2 := hm10021; hr10020 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10200 : R.eq 14 24 = false → R.eq 20 24 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9934; let u1 := hm9968; let u2 := hm10065; hr10024 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c10226 : R.eq 14 16 = false → R.eq 16 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9895; let u2 := hm10023; hr10058 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c10237 : R.eq 13 19 = false → R.eq 19 24 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9856; let u1 := hm9949; let u2 := hm10069; hr10078 u1 (R.symmF a0) a1 (R.symmF u2) a2 u0
  have c10243 : R.eq 5 26 = false → R.eq 8 13 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm9900; let u1 := hm9990; let u2 := hm10040; hr10085 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10246 : R.eq 20 24 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9853; let u1 := hm9878; let u2 := hm9887; let u3 := hm9895; let u4 := hm9913; let u5 := hm9934; let u6 := hm9949; let u7 := hm9990; let u8 := hm9995; let u9 := hm10012; let u10 := hm10037; let u11 := hm10065; let u12 := hm10066; let u13 := R.transF1 (R.symm 20 24 a0) u6; let u14 := R.transF1 (R.symm 20 24 a0) u11; let u15 := R.transF1 (R.symm 20 24 a0) u4; let u16 := R.transF1 (R.symm 26 27 a1) u3; let u17 := of_f (fun u_h => c10099 u_h u14 u16); let u18 := of_f (fun u_h => c10180 u14 u13 u_h); let u19 := R.transF1 (R.symm 19 26 u18) u0; let u20 := R.transF1 (R.symm 19 26 u18) u1; let u21 := of_f (fun u_h => c10167 u_h u15 u19); let u22 := R.transF1 (R.symm 26 27 a1) u20; let u23 := R.transF1 (R.symm 9 27 u17) u2; let u24 := R.transF1 (R.symm 12 18 u21) u10; c10119 u23 u24 u22
  have c10247 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9831; let u1 := hm9844; let u2 := hm9852; let u3 := hm9856; let u4 := hm9859; let u5 := hm9875; let u6 := hm9878; let u7 := hm9880; let u8 := hm9895; let u9 := hm9900; let u10 := hm9938; let u11 := hm9956; let u12 := hm9997; let u13 := hm10016; let u14 := hm10021; let u15 := hm10029; let u16 := hm10040; let u17 := hm10054; let u18 := hm10065; let u19 := hm10068; let u20 := hm10069; let u21 := hm10073; let u22 := of_t (fun u_h => c10246 u_h a0); let u23 := R.transF1 (R.symm 26 27 a0) u8; let u24 := of_f (fun u_h => c10200 u_h u22 u23); let u25 := R.transF1 (R.symm 14 24 u24) (R.symmF u0); let u26 := R.transF2 (R.symm 14 24 u24) (R.symmF u7); let u27 := R.transF1 (R.symm 14 24 u24) u21; let u28 := of_f (fun u_h => c10178 u25 u22 u_h); let u29 := of_f (fun u_h => c10237 u_h u25 u22); let u30 := R.transF1 (R.symm 20 25 u28) u20; let u31 := R.transF2 u29 u9; let u32 := R.transF1 u29 u6; let u33 := R.transF1 (R.symm 13 19 u29) u16; let u34 := R.symm 13 7 (r4_2 hr9846 u3 u30 u5 (R.symmF u27) (R.symmF u17)); let u35 := of_f (fun u_h => c10096 u_h u25 u31); let u36 := of_f (fun u_h => c10144 u_h u33 u26); let u37 := R.transF1 (R.symm 7 13 u34) u12; let u38 := R.transF1 (R.symm 18 26 u35) u1; let u39 := R.transF1 (R.symm 18 26 u35) u4; let u40 := R.transF1 (R.symm 5 14 u36) u19; let u41 := of_f (fun u_h => c10199 u37 u_h u38); let u42 := of_f (fun u_h => c10243 u39 u32 u_h); let u43 := R.transF1 (R.symm 14 24 u24) u40; let u44 := R.transF2 (R.symm 0 26 u41) (R.symmF u2); let u45 := R.trans 0 26 8 u41 (R.symm 8 26 u42); let u46 := R.symm 23 0 (r4_4 hr9901 (R.symmF u13) (R.symmF u43) (R.symmF u44) (R.symmF u11) (R.symmF u15)); R.transC (R.symm 0 8 u45) u46 u10
  have c10248 : R.eq 20 24 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9844; let u2 := hm9852; let u3 := hm9856; let u4 := hm9859; let u5 := hm9875; let u6 := hm9878; let u7 := hm9880; let u8 := hm9900; let u9 := hm9938; let u10 := hm9956; let u11 := hm9997; let u12 := hm10016; let u13 := hm10021; let u14 := hm10029; let u15 := hm10040; let u16 := hm10054; let u17 := hm10065; let u18 := hm10068; let u19 := hm10069; let u20 := hm10073; let u21 := of_f (fun u_h => c10200 u_h a0 a1); let u22 := R.transF1 (R.symm 14 24 u21) (R.symmF u0); let u23 := R.transF2 (R.symm 14 24 u21) (R.symmF u7); let u24 := R.transF1 (R.symm 14 24 u21) u20; let u25 := of_f (fun u_h => c10178 u22 a0 u_h); let u26 := of_f (fun u_h => c10237 u_h u22 a0); let u27 := R.transF1 (R.symm 20 25 u25) u19; let u28 := R.transF2 u26 u8; let u29 := R.transF1 u26 u6; let u30 := R.transF1 (R.symm 13 19 u26) u15; let u31 := R.symm 13 7 (r4_2 hr9846 u3 u27 u5 (R.symmF u24) (R.symmF u16)); let u32 := of_f (fun u_h => c10096 u_h u22 u28); let u33 := R.transF1 (R.symm 18 26 u32) u1; let u34 := R.transF1 (R.symm 18 26 u32) u4; let u35 := of_f (fun u_h => c10144 u_h u30 u23); let u36 := R.transF1 (R.symm 7 13 u31) u11; let u37 := of_f (fun u_h => c10199 u36 u_h u33); let u38 := of_f (fun u_h => c10243 u34 u29 u_h); let u39 := R.transF1 (R.symm 5 14 u35) u18; let u40 := R.transF2 (R.symm 0 26 u37) (R.symmF u2); let u41 := R.trans 0 26 8 u37 (R.symm 8 26 u38); let u42 := R.transF1 (R.symm 14 24 u21) u39; let u43 := R.symm 23 0 (r4_4 hr9901 (R.symmF u12) (R.symmF u42) (R.symmF u40) (R.symmF u10) (R.symmF u14)); R.transC (R.symm 0 8 u41) u43 u9
  have c10249 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9840; let u1 := hm9853; let u2 := hm9878; let u3 := hm9880; let u4 := hm9895; let u5 := hm9913; let u6 := hm9934; let u7 := hm9949; let u8 := hm9995; let u9 := hm10012; let u10 := hm10037; let u11 := hm10065; let u12 := of_t (fun u_h => c10247 u_h); let u13 := of_f (fun u_h => c10248 u_h a0); let u14 := R.transF1 (R.symm 20 24 u13) u7; let u15 := R.transF1 (R.symm 20 24 u13) u11; let u16 := R.transF1 (R.symm 20 24 u13) u5; let u17 := of_f (fun u_h => c10180 u15 u14 u_h); let u18 := R.transF1 (R.symm 19 26 u17) u1; let u19 := of_f (fun u_h => c10089 u_h u18 u15); let u20 := of_f (fun u_h => c10099 u_h u15 a0); let u21 := R.transF1 (R.symm 19 26 u17) u2; let u22 := of_f (fun u_h => c10167 u_h u16 u18); let u23 := R.transF1 (R.symm 14 18 u19) u0; let u24 := R.transF2 (R.symm 9 27 u20) (R.symmF u12); let u25 := R.transF1 u22 u23; c10103 u21 u25 u24
  exact let u0 := hm9844; let u1 := hm9853; let u2 := hm9859; let u3 := hm9879; let u4 := hm9880; let u5 := hm9895; let u6 := hm9900; let u7 := hm9934; let u8 := hm9969; let u9 := hm9972; let u10 := hm10021; let u11 := hm10029; let u12 := hm10040; let u13 := hm10059; let u14 := hm10066; let u15 := hm10068; let u16 := of_f (fun u_h => c10249 u_h); let u17 := R.transF2 (R.symm 14 27 u16) (R.symmF u7); let u18 := R.transF2 (R.symm 14 27 u16) (R.symmF u14); let u19 := R.transF2 (R.symm 14 27 u16) (R.symmF u13); let u20 := R.transF2 (R.symm 14 27 u16) (R.symmF u8); let u21 := of_f (fun u_h => c10089 u18 u_h u17); let u22 := R.transF1 (R.symm 18 26 u21) (R.symmF u1); let u23 := R.transF1 (R.symm 18 26 u21) u0; let u24 := R.transF1 (R.symm 18 26 u21) u2; let u25 := of_f (fun u_h => c10162 u19 u_h u22); let u26 := of_f (fun u_h => c10226 u20 u_h u22); let u27 := R.transF1 (R.symm 17 26 u25) u3; let u28 := R.transF1 (R.symm 16 26 u26) u9; let u29 := R.symm 13 2 (r4_4 hr9867 (R.symmF u6) (R.symmF u24) (R.symmF u27) (R.symmF u12) (R.symmF u15)); let u30 := of_f (fun u_h => c10199 u_h u28 u23); R.transC u30 (R.symm 2 13 u29) u11

theorem bad24_155 : ¬ PathGood 2 4 (codeToTourney 8 33554944) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 33554944 c
  have hm9837 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9945 : R.eq 25 27 = false := hm2_of hnomono 4 7 6 rfl
  have hm9993 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9866 : R.eq 24 25 = false := R.symmF (hm2_of hnomono 4 7 3 rfl)
  have hm9956 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm9995 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9863 : R.eq 19 25 = false := hm2_of hnomono 6 4 7 rfl
  have hm9867 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9891 : R.eq 25 26 = false := hm2_of hnomono 4 7 5 rfl
  have hm9831 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9877 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9957 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm9878 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9970 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9892 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9929 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9935 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9871 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9874 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9979 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9893 : R.eq 14 25 = false := hm2_of hnomono 5 4 7 rfl
  have hm9992 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9852 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9868 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9908 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9971 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm9982 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9855 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm9882 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9950 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9926 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9946 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm9996 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9998 : R.eq 9 25 = false := hm2_of hnomono 3 4 7 rfl
  have hm9857 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9934 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9963 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10007 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9846 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9944 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9960 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9999 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr9848 : R.eq 25 27 = false → R.eq 25 18 = false → R.eq 25 4 = false → R.eq 27 18 = false → R.eq 27 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 4 7 6 3 1 rfl
  have hr9870 : R.eq 25 24 = false → R.eq 25 5 = false → R.eq 25 2 = false → R.eq 24 5 = false → R.eq 24 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 7 3 2 1 rfl
  have hr9881 : R.eq 19 25 = false → R.eq 19 26 = false → R.eq 19 11 = false → R.eq 25 26 = false → R.eq 25 11 = false → R.eq 26 11 = false → False := hr4_of hnorain 6 4 7 5 1 rfl
  have hr9895 : R.eq 24 9 = false → R.eq 24 8 = false → R.eq 24 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 3 4 2 1 rfl
  have hr9899 : R.eq 25 26 = false → R.eq 25 13 = false → R.eq 25 5 = false → R.eq 26 13 = false → R.eq 26 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 7 5 3 2 rfl
  have hr9902 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 2 = false → R.eq 20 12 = false → R.eq 20 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 7 6 5 2 1 rfl
  have hr9903 : R.eq 26 14 = false → R.eq 26 8 = false → R.eq 26 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 5 4 2 0 rfl
  have hr9905 : R.eq 20 14 = false → R.eq 20 25 = false → R.eq 20 24 = false → R.eq 14 25 = false → R.eq 14 24 = false → R.eq 25 24 = false → False := hr4_of hnorain 6 5 4 7 3 rfl
  have hr9911 : R.eq 19 25 = false → R.eq 19 26 = false → R.eq 19 13 = false → R.eq 25 26 = false → R.eq 25 13 = false → R.eq 26 13 = false → False := hr4_of hnorain 6 4 7 5 3 rfl
  have hr9922 : R.eq 25 27 = false → R.eq 25 18 = false → R.eq 25 5 = false → R.eq 27 18 = false → R.eq 27 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 4 7 6 3 2 rfl
  have hr9928 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr9938 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 5 3 4 2 rfl
  have hr9940 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 1 = false → R.eq 18 5 = false → R.eq 18 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 7 6 3 2 0 rfl
  have hr9941 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 7 = false → R.eq 13 9 = false → R.eq 13 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 7 5 3 4 1 rfl
  have hr9947 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr9954 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9958 : R.eq 25 26 = false → R.eq 25 12 = false → R.eq 25 1 = false → R.eq 26 12 = false → R.eq 26 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 4 7 5 2 0 rfl
  have hr9964 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 5 3 4 2 0 rfl
  have hr9969 : R.eq 24 9 = false → R.eq 24 7 = false → R.eq 24 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 3 4 1 0 rfl
  have hr9981 : R.eq 25 27 = false → R.eq 25 20 = false → R.eq 25 12 = false → R.eq 27 20 = false → R.eq 27 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 4 7 6 5 2 rfl
  have hr9988 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr9948 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 25 = false → R.eq 13 9 = false → R.eq 13 25 = false → R.eq 9 25 = false → False := hr4_of hnorain 6 5 3 4 7 rfl
  have hr9994 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 7 6 5 3 4 rfl
  have hr9847 : R.eq 19 25 = false → R.eq 19 26 = false → R.eq 19 12 = false → R.eq 25 26 = false → R.eq 25 12 = false → R.eq 26 12 = false → False := hr4_of hnorain 6 4 7 5 2 rfl
  have hr9900 : R.eq 13 9 = false → R.eq 13 25 = false → R.eq 13 27 = false → R.eq 9 25 = false → R.eq 9 27 = false → R.eq 25 27 = false → False := hr4_of hnorain 5 3 4 7 6 rfl
  have hr9845 : R.eq 18 5 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 3 2 1 0 rfl
  have hr9834 : R.eq 25 27 = false → R.eq 25 20 = false → R.eq 25 13 = false → R.eq 27 20 = false → R.eq 27 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 4 7 6 5 3 rfl
  have hr9833 : R.eq 25 24 = false → R.eq 25 4 = false → R.eq 25 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 7 3 1 0 rfl
  have hr9841 : R.eq 19 25 = false → R.eq 19 24 = false → R.eq 19 5 = false → R.eq 25 24 = false → R.eq 25 5 = false → R.eq 24 5 = false → False := hr4_of hnorain 6 4 7 3 2 rfl
  have hr9890 : R.eq 13 5 = false → R.eq 13 2 = false → R.eq 13 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 3 2 1 0 rfl
  have c10010 : R.eq 4 25 = false → R.eq 4 27 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9945; let u2 := hm9993; hr9848 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10014 : R.eq 2 24 = false → R.eq 2 25 = false → R.eq 5 25 = false → False := fun a0 a1 a2 => let u0 := hm9866; let u1 := hm9956; let u2 := hm9995; hr9870 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10018 : R.eq 11 19 = false → R.eq 11 25 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9867; let u2 := hm9891; hr9881 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c10025 : R.eq 2 9 = false → R.eq 2 24 = false → R.eq 8 24 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9877; let u2 := hm9957; hr9895 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10029 : R.eq 5 25 = false → R.eq 5 26 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9878; let u1 := hm9891; let u2 := hm9970; hr9899 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10031 : R.eq 2 20 = false → R.eq 2 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9892; let u1 := hm9929; let u2 := hm9935; hr9902 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10032 : R.eq 1 14 = false → R.eq 1 26 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm9871; let u1 := hm9874; let u2 := hm9979; hr9903 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10034 : R.eq 14 24 = false → R.eq 20 24 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9866; let u1 := hm9893; let u2 := hm9992; hr9905 (R.symmF u2) a2 a1 u1 a0 (R.symmF u0)
  have c10038 : R.eq 13 19 = false → R.eq 13 25 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9878; let u2 := hm9891; hr9911 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c10043 : R.eq 5 25 = false → R.eq 5 27 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9945; let u2 := hm9993; hr9922 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10047 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm9877; let u2 := hm9908; hr9928 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10051 : R.eq 8 13 = false → R.eq 8 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9878; let u2 := hm9971; hr9938 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10053 : R.eq 1 18 = false → R.eq 1 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9982; let u2 := hm9993; hr9940 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10054 : R.eq 7 13 = false → R.eq 7 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9878; let u2 := hm9971; hr9941 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10057 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9993; let u2 := hm9995; hr9947 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10062 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9882; let u1 := hm9908; let u2 := hm9950; hr9954 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10064 : R.eq 1 25 = false → R.eq 1 26 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9891; let u1 := hm9926; let u2 := hm9946; hr9958 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10066 : R.eq 1 9 = false → R.eq 1 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9871; let u2 := hm9971; hr9964 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10071 : R.eq 0 9 = false → R.eq 0 24 = false → R.eq 7 24 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9950; let u2 := hm9957; hr9969 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10078 : R.eq 12 25 = false → R.eq 12 27 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9892; let u1 := hm9929; let u2 := hm9945; hr9981 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c10083 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9871; let u1 := hm9979; let u2 := hm9992; hr9988 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10084 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9929; let u1 := hm9945; let u2 := hm9971; let u3 := hm9996; let u4 := hm9998; let u5 := r4_4 hr9948 (R.symmF u3) (R.symmF a0) a2 (R.symmF u2) u4; let u6 := R.transF2 (R.symm 13 25 u5) u1; hr9994 (R.symmF u0) (R.symmF u6) (R.symmF a1) (R.symmF u3) (R.symmF a0) (R.symmF u2)
  have c10093 : R.eq 20 25 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9852; let u2 := hm9855; let u3 := hm9857; let u4 := hm9863; let u5 := hm9878; let u6 := hm9891; let u7 := hm9892; let u8 := hm9893; let u9 := hm9908; let u10 := hm9934; let u11 := hm9935; let u12 := hm9945; let u13 := hm9946; let u14 := hm9963; let u15 := hm9970; let u16 := hm9971; let u17 := hm9979; let u18 := hm9982; let u19 := hm9993; let u20 := hm9995; let u21 := hm9996; let u22 := hm9998; let u23 := hm10007; let u24 := R.transF1 (R.symm 20 25 a0) u21; let u25 := R.transF1 (R.symm 20 25 a0) u7; let u26 := R.transF1 (R.symm 26 27 a1) u5; let u27 := R.transF1 (R.symm 20 25 a0) u10; let u28 := R.transF1 a1 u9; let u29 := R.symm 19 12 (r4_2 hr9847 u4 u28 u6 (R.symmF u25) (R.symmF u13)); let u30 := r4_4 hr9900 (R.symmF u16) u24 u26 u22 u12; let u31 := R.transF1 (R.symm 9 27 u30) u2; let u32 := of_f (fun u_h => c10018 u_h u27 u28); let u33 := R.transF1 (R.symm 12 19 u29) u11; let u34 := R.trans 9 27 26 u30 (R.symm 26 27 a1); let u35 := R.transF1 (R.symm 9 27 u30) u0; let u36 := R.transF1 (R.symm 11 19 u32) u23; let u37 := of_f (fun u_h => c10062 u36 u_h u31); let u38 := R.trans 0 27 9 u37 (R.symm 9 27 u30); let u39 := R.transF2 (R.symm 0 9 u38) u22; let u40 := R.transF2 (R.symm 0 9 u38) u3; let u41 := R.transF1 (R.symm 9 26 u34) u0; let u42 := of_f (fun u_h => c10047 u33 u_h u35); let u43 := R.transF2 (R.symm 2 27 u42) (R.symmF u19); let u44 := R.symm 5 0 (r4_4 hr9845 (R.symmF u1) (R.symmF u43) (R.symmF u40) (R.symmF u20) (R.symmF u14)); let u45 := R.transF2 u44 u39; let u46 := of_f (fun u_h => c10029 u45 u_h u24); let u47 := R.transF1 (R.symm 5 26 u46) u18; let u48 := of_f (fun u_h => c10064 u_h u47 u25); let u49 := of_f (fun u_h => c10032 u_h u47 u41); R.transC (R.symm 1 14 u49) u48 u8
  have c10094 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9846; let u1 := hm9855; let u2 := hm9863; let u3 := hm9866; let u4 := hm9878; let u5 := hm9929; let u6 := hm9935; let u7 := hm9944; let u8 := hm9945; let u9 := hm9946; let u10 := hm9956; let u11 := hm9957; let u12 := hm9960; let u13 := hm9963; let u14 := hm9970; let u15 := hm9992; let u16 := hm9995; let u17 := hm9996; let u18 := hm9998; let u19 := hm9999; let u20 := of_t (fun u_h => c10093 u_h a0); let u21 := R.transF1 (R.symm 26 27 a0) u4; let u22 := R.symm 25 13 (r4_2 hr9834 u8 (R.symmF u20) (R.symmF u5) (R.symmF u21) (R.symmF u17)); let u23 := R.transF1 (R.symm 13 25 u22) u12; let u24 := R.transF1 (R.symm 13 25 u22) u14; let u25 := R.transF1 (R.symm 26 27 a0) u9; let u26 := of_f (fun u_h => c10078 u_h u25 u20); let u27 := R.transF1 (R.symm 12 25 u26) u6; let u28 := of_f (fun u_h => c10014 u_h u27 u24); let u29 := R.transF1 (R.symm 2 24 u28) u13; let u30 := R.symm 25 0 (r4_2 hr9833 (R.symmF u3) (R.symmF u23) (R.symmF u7) (R.symmF u29) (R.symmF u0)); let u31 := R.transF2 (R.symm 0 25 u30) (R.symmF u2); let u32 := R.transF2 (R.symm 0 25 u30) (R.symmF u18); let u33 := of_f (fun u_h => c10071 u32 u29 u_h); let u34 := R.transF1 (R.symm 7 24 u33) (R.symmF u19); let u35 := of_f (fun u_h => c10034 u34 u_h u20); let u36 := R.transF1 u35 u11; let u37 := of_f (fun u_h => c10084 u36 u_h u20); let u38 := R.transF1 (R.symm 9 27 u37) u32; let u39 := R.transF1 (R.symm 9 27 u37) u1; c10062 u31 u38 u39
  have c10095 : R.eq 12 25 = true → R.eq 9 27 = true → R.eq 13 25 = true → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9855; let u2 := hm9863; let u3 := hm9866; let u4 := hm9935; let u5 := hm9944; let u6 := hm9956; let u7 := hm9960; let u8 := hm9963; let u9 := hm9970; let u10 := hm9995; let u11 := hm9998; let u12 := R.transF1 (R.symm 13 25 a2) u7; let u13 := R.transF1 (R.symm 13 25 a2) u9; let u14 := R.transF1 (R.symm 12 25 a0) u4; let u15 := of_f (fun u_h => c10014 u_h u14 u13); let u16 := R.transF1 (R.symm 2 24 u15) u8; let u17 := R.symm 25 0 (r4_2 hr9833 (R.symmF u3) (R.symmF u12) (R.symmF u5) (R.symmF u16) (R.symmF u0)); let u18 := R.transF2 (R.symm 0 25 u17) (R.symmF u11); let u19 := R.transF1 (R.symm 9 27 a1) u18; let u20 := R.transF1 (R.symm 9 27 a1) u1; let u21 := R.transF2 (R.symm 0 25 u17) (R.symmF u2); c10062 u21 u19 u20
  have c10096 : R.eq 12 25 = false → R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9891; let u2 := hm9908; let u3 := hm9946; let u4 := R.symm 19 12 (r4_2 hr9847 u0 a1 u1 (R.symmF a0) (R.symmF u3)); let u5 := of_f (fun u_h => c10078 a0 u_h a2); R.transC (R.symm 12 19 u4) u5 u2
  have c10097 : R.eq 13 27 = false → R.eq 12 25 = true → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9866; let u2 := hm9929; let u3 := hm9935; let u4 := hm9944; let u5 := hm9945; let u6 := hm9956; let u7 := hm9957; let u8 := hm9960; let u9 := hm9963; let u10 := hm9970; let u11 := hm9992; let u12 := hm9995; let u13 := hm9996; let u14 := hm9998; let u15 := hm9999; let u16 := R.transF1 (R.symm 12 25 a1) u3; let u17 := R.symm 25 13 (r4_2 hr9834 u5 (R.symmF a2) (R.symmF u2) (R.symmF a0) (R.symmF u13)); let u18 := R.transF1 (R.symm 13 25 u17) u8; let u19 := R.transF1 (R.symm 13 25 u17) u10; let u20 := of_f (fun u_h => c10014 u_h u16 u19); let u21 := R.transF1 (R.symm 2 24 u20) u9; let u22 := R.symm 25 0 (r4_2 hr9833 (R.symmF u1) (R.symmF u18) (R.symmF u4) (R.symmF u21) (R.symmF u0)); let u23 := R.transF2 (R.symm 0 25 u22) (R.symmF u14); let u24 := of_f (fun u_h => c10071 u23 u21 u_h); let u25 := R.transF1 (R.symm 7 24 u24) (R.symmF u15); let u26 := of_f (fun u_h => c10034 u25 u_h a2); let u27 := R.transF1 u26 u7; let u28 := of_f (fun u_h => c10084 u27 u_h a2); c10095 a1 u28 u17
  have c10098 : R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9908; let u1 := hm9945; let u2 := of_f (fun u_h => c10096 u_h a0 a1); let u3 := of_f (fun u_h => c10097 u_h u2 a1); let u4 := R.transF2 (R.symm 13 27 u3) (R.symmF u1); let u5 := of_f (fun u_h => c10038 u_h u4 a0); R.transC (R.symm 13 19 u5) u3 u0
  have c10099 : R.eq 5 25 = false → R.eq 2 25 = false → R.eq 7 24 = false → R.eq 5 27 = false → False := fun a0 a1 a2 a3 => let u0 := hm9837; let u1 := hm9846; let u2 := hm9866; let u3 := hm9944; let u4 := hm9945; let u5 := hm9956; let u6 := hm9963; let u7 := hm9993; let u8 := hm9995; let u9 := hm9998; let u10 := of_f (fun u_h => c10043 a0 a3 u_h); let u11 := of_f (fun u_h => c10014 u_h a1 a0); let u12 := R.transF1 (R.symm 2 24 u11) u6; let u13 := of_f (fun u_h => c10071 u_h u12 a2); let u14 := R.transF1 (R.symm 18 25 u10) u0; let u15 := R.symm 25 0 (r4_2 hr9833 (R.symmF u2) (R.symmF u14) (R.symmF u3) (R.symmF u12) (R.symmF u1)); R.transC (R.symm 0 9 u13) u15 u9
  have c10100 : R.eq 2 24 = true → R.eq 0 5 = false → R.eq 7 24 = false → R.eq 12 27 = false → R.eq 20 24 = false → False := fun a0 a1 a2 a3 a4 => let u0 := hm9852; let u1 := hm9857; let u2 := hm9929; let u3 := hm9935; let u4 := hm9963; let u5 := hm9993; let u6 := hm9995; let u7 := R.transF1 (R.symm 2 24 a0) u4; let u8 := R.transF2 (R.symm 2 24 a0) (R.symmF a4); let u9 := of_f (fun u_h => c10071 u_h u7 a2); let u10 := of_f (fun u_h => c10031 u8 u_h a3); let u11 := R.transF2 (R.symm 0 9 u9) u1; let u12 := R.transF2 (R.symm 2 27 u10) (R.symmF u5); hr9845 (R.symmF u0) (R.symmF u12) (R.symmF u11) (R.symmF u6) (R.symmF a1) (R.symmF u4)
  have c10101 : R.eq 12 25 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9846; let u1 := hm9852; let u2 := hm9857; let u3 := hm9935; let u4 := hm9945; let u5 := hm9957; let u6 := hm9960; let u7 := hm9970; let u8 := hm9971; let u9 := hm9979; let u10 := hm9992; let u11 := hm9993; let u12 := hm9995; let u13 := hm9996; let u14 := hm9998; let u15 := hm9999; let u16 := of_f (fun u_h => c10097 u_h a0 a1); let u17 := R.transF2 (R.symm 12 25 a0) u4; let u18 := R.transF1 (R.symm 12 25 a0) u3; let u19 := R.transF1 (R.symm 13 27 u16) u7; let u20 := R.transF2 (R.symm 13 27 u16) (R.symmF u4); let u21 := R.symm 20 9 (r4_1 hr9948 (R.symmF u13) a1 (R.symmF u8) u20 u14); let u22 := R.transF2 u21 u5; let u23 := of_f (fun u_h => c10034 u_h u22 a1); let u24 := R.transF1 (R.symm 13 27 u16) u6; let u25 := R.transF1 (R.symm 13 27 u16) u8; let u26 := R.transF1 (R.symm 14 24 u23) u9; let u27 := R.transF1 (R.symm 14 24 u23) u15; let u28 := of_f (fun u_h => c10099 u_h u18 u27 u19); let u29 := R.transF1 (R.symm 5 25 u28) (R.symmF u1); let u30 := of_f (fun u_h => c10010 u_h u24 u29); let u31 := R.transF1 (R.symm 4 25 u30) u0; let u32 := R.transF1 u28 u31; let u33 := of_t (fun u_h => c10100 u_h u32 u27 u17 u22); let u34 := of_f (fun u_h => c10025 u_h u33 u26); let u35 := R.transF2 (R.symm 2 9 u34) u25; let u36 := R.transF2 (R.symm 2 9 u34) u2; c10057 u36 u35 u19
  have c10102 : R.eq 5 25 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9857; let u1 := hm9874; let u2 := hm9878; let u3 := hm9945; let u4 := hm9970; let u5 := hm9971; let u6 := hm9982; let u7 := hm9992; let u8 := hm9993; let u9 := hm9996; let u10 := hm9998; let u11 := of_t (fun u_h => c10094 u_h); let u12 := R.transF2 (R.symm 5 25 a0) u3; let u13 := R.transF1 (R.symm 5 25 a0) u6; let u14 := of_t (fun u_h => c10101 u_h a1); let u15 := of_f (fun u_h => c10064 u13 u_h u14); let u16 := R.transF2 (R.symm 1 26 u15) u11; let u17 := R.transF2 (R.symm 1 26 u15) (R.symmF u1); let u18 := R.transF2 (R.symm 1 26 u15) (R.symmF u2); let u19 := of_f (fun u_h => c10053 u_h u16 u12); let u20 := R.transF2 (R.symm 1 18 u19) (R.symmF u0); let u21 := of_f (fun u_h => c10066 u20 u18 u_h); let u22 := R.transF2 (R.symm 8 13 u21) u9; let u23 := of_f (fun u_h => c10083 u17 u_h u22); let u24 := R.transF1 (R.symm 5 25 a0) (R.symmF u4); let u25 := R.symm 20 9 (r4_1 hr9948 (R.symmF u9) a1 (R.symmF u5) u24 u10); R.transC u23 (R.symm 9 20 u25) u20
  have c10103 : R.eq 9 20 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9863; let u1 := hm9866; let u2 := hm9868; let u3 := hm9874; let u4 := hm9893; let u5 := hm9956; let u6 := hm9957; let u7 := hm9979; let u8 := hm9982; let u9 := hm9992; let u10 := of_f (fun u_h => c10098 u_h a1); let u11 := R.transF1 (R.symm 19 26 u10) u2; let u12 := R.transF2 a0 u6; let u13 := of_t (fun u_h => c10101 u_h a1); let u14 := of_t (fun u_h => c10102 u_h a1); let u15 := R.transF1 u10 u3; let u16 := of_f (fun u_h => c10034 u_h u12 a1); let u17 := R.transF1 (R.symm 14 24 u16) (R.symmF u15); let u18 := R.symm 19 5 (r4_2 hr9841 u0 u17 (R.symmF u1) (R.symmF u14) (R.symmF u5)); let u19 := R.trans 5 19 26 u18 u10; let u20 := R.transF1 (R.symm 5 26 u19) u8; let u21 := of_f (fun u_h => c10064 u_h u20 u13); let u22 := of_f (fun u_h => c10032 u_h u20 u11); R.transC (R.symm 1 14 u22) u21 u4
  have c10104 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9846; let u1 := hm9866; let u2 := hm9868; let u3 := hm9877; let u4 := hm9882; let u5 := hm9944; let u6 := hm9950; let u7 := hm9956; let u8 := hm9960; let u9 := hm9963; let u10 := hm9970; let u11 := hm9971; let u12 := hm9995; let u13 := hm9996; let u14 := hm9998; let u15 := of_t (fun u_h => c10094 u_h); let u16 := of_f (fun u_h => c10098 u_h a0); let u17 := of_t (fun u_h => c10103 u_h a0); let u18 := of_f (fun u_h => c10084 u17 u_h a0); let u19 := R.transF1 (R.symm 19 26 u16) u2; let u20 := R.transF1 (R.symm 19 26 u16) u4; let u21 := r4_4 hr9948 (R.symmF u13) (R.symmF u17) a0 (R.symmF u11) u14; let u22 := R.transF2 (R.symm 9 27 u18) (R.symmF u15); let u23 := of_f (fun u_h => c10054 u_h u20 u22); let u24 := R.transF1 (R.symm 13 25 u21) u8; let u25 := of_f (fun u_h => c10051 u_h u19 u22); let u26 := R.transF1 (R.symm 7 13 u23) u6; let u27 := R.transF1 (R.symm 8 13 u25) u3; let u28 := R.transF1 (R.symm 13 25 u21) u26; let u29 := R.symm 5 0 (r4_4 hr9890 (R.symmF u10) (R.symmF u27) (R.symmF u26) (R.symmF u12) (R.symmF u9)); let u30 := R.symm 24 0 (r4_4 hr9833 (R.symmF u1) (R.symmF u24) (R.symmF u28) (R.symmF u5) (R.symmF u0)); R.transC (R.symm 0 5 u29) u30 u7
  have c10116 : R.eq 5 25 = false → False := fun a0 => let u0 := hm9857; let u1 := hm9878; let u2 := hm9892; let u3 := hm9893; let u4 := hm9945; let u5 := hm9970; let u6 := hm9971; let u7 := hm9979; let u8 := hm9982; let u9 := hm9993; let u10 := hm9996; let u11 := of_t (fun u_h => c10094 u_h); let u12 := of_f (fun u_h => c10104 u_h); let u13 := R.transF1 (R.symm 20 25 u12) u10; let u14 := R.transF1 (R.symm 20 25 u12) u2; let u15 := of_f (fun u_h => c10029 a0 u_h u13); let u16 := R.transF2 (R.symm 5 26 u15) u11; let u17 := R.transF1 (R.symm 5 26 u15) u8; let u18 := of_f (fun u_h => c10064 u_h u17 u14); let u19 := R.transF2 (R.symm 1 25 u18) u4; let u20 := of_f (fun u_h => c10053 u_h u19 u16); let u21 := R.transF2 (R.symm 1 18 u20) (R.symmF u0); let u22 := R.transF2 (R.symm 1 25 u18) (R.symmF u3); let u23 := R.transF2 (R.symm 1 25 u18) (R.symmF u13); let u24 := of_f (fun u_h => c10066 u21 u23 u_h); let u25 := of_f (fun u_h => c10032 u22 u17 u_h); R.transC (R.symm 8 13 u24) u25 u1
  exact let u0 := hm9857; let u1 := hm9874; let u2 := hm9878; let u3 := hm9892; let u4 := hm9945; let u5 := hm9971; let u6 := hm9982; let u7 := hm9992; let u8 := hm9993; let u9 := hm9996; let u10 := of_t (fun u_h => c10094 u_h); let u11 := of_f (fun u_h => c10104 u_h); let u12 := R.transF1 (R.symm 20 25 u11) u3; let u13 := of_f (fun u_h => c10116 u_h); let u14 := R.transF2 (R.symm 5 25 u13) u4; let u15 := R.transF1 (R.symm 5 25 u13) u6; let u16 := of_f (fun u_h => c10064 u15 u_h u12); let u17 := R.transF1 u11 u15; let u18 := R.transF2 (R.symm 1 26 u16) u10; let u19 := R.transF2 (R.symm 1 26 u16) (R.symmF u1); let u20 := R.transF2 (R.symm 1 26 u16) (R.symmF u2); let u21 := of_f (fun u_h => c10053 u_h u18 u14); let u22 := of_f (fun u_h => c10083 u19 u17 u_h); let u23 := R.transF2 (R.symm 1 18 u21) (R.symmF u0); let u24 := R.transF2 (R.symm 8 20 u22) (R.symmF u9); c10066 u23 u20 u24

theorem bad24_156 : ¬ PathGood 2 4 (codeToTourney 8 33554976) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 33554976 c
  have hm9868 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm9963 : R.eq 25 27 = false := hm2_of hnomono 4 7 6 rfl
  have hm10022 : R.eq 9 25 = false := hm2_of hnomono 3 4 7 rfl
  have hm9865 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9899 : R.eq 25 26 = false := hm2_of hnomono 4 7 5 rfl
  have hm9843 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9877 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9958 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9831 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9854 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm10018 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9883 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9984 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10006 : R.eq 5 23 = false := R.symmF (hm2_of hnomono 7 2 3 rfl)
  have hm10026 : R.eq 23 25 = false := R.symmF (hm2_of hnomono 4 7 2 rfl)
  have hm9861 : R.eq 19 25 = false := hm2_of hnomono 6 4 7 rfl
  have hm9884 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9901 : R.eq 14 25 = false := hm2_of hnomono 5 4 7 rfl
  have hm10017 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9933 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm9852 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm9866 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9919 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9993 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm10003 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9900 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9942 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9949 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9964 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10020 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm10024 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9950 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9980 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10033 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9837 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9966 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10023 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9878 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9889 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hr9871 : R.eq 5 9 = false → R.eq 5 25 = false → R.eq 5 27 = false → R.eq 9 25 = false → R.eq 9 27 = false → R.eq 25 27 = false → False := hr4_of hnorain 2 3 4 7 6 rfl
  have hr9881 : R.eq 9 25 = false → R.eq 9 26 = false → R.eq 9 11 = false → R.eq 25 26 = false → R.eq 25 11 = false → R.eq 26 11 = false → False := hr4_of hnorain 3 4 7 5 1 rfl
  have hr9893 : R.eq 8 5 = false → R.eq 8 4 = false → R.eq 8 0 = false → R.eq 5 4 = false → R.eq 5 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 2 3 1 0 rfl
  have hr9896 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 8 = false → R.eq 18 9 = false → R.eq 18 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 6 3 4 2 rfl
  have hr9906 : R.eq 9 8 = false → R.eq 9 2 = false → R.eq 9 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 3 4 2 1 0 rfl
  have hr9917 : R.eq 25 23 = false → R.eq 25 5 = false → R.eq 25 4 = false → R.eq 23 5 = false → R.eq 23 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 4 7 2 3 1 rfl
  have hr9922 : R.eq 19 25 = false → R.eq 19 26 = false → R.eq 19 13 = false → R.eq 25 26 = false → R.eq 25 13 = false → R.eq 26 13 = false → False := hr4_of hnorain 6 4 7 5 3 rfl
  have hr9930 : R.eq 20 14 = false → R.eq 20 25 = false → R.eq 20 23 = false → R.eq 14 25 = false → R.eq 14 23 = false → R.eq 25 23 = false → False := hr4_of hnorain 6 5 4 7 2 rfl
  have hr9939 : R.eq 25 23 = false → R.eq 25 2 = false → R.eq 25 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 7 2 1 0 rfl
  have hr9945 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 7 = false → R.eq 18 9 = false → R.eq 18 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 7 6 3 4 1 rfl
  have hr9947 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 7 6 4 2 3 rfl
  have hr9954 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 5 3 4 2 rfl
  have hr9959 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 7 = false → R.eq 13 9 = false → R.eq 13 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 7 5 3 4 1 rfl
  have hr9977 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr9981 : R.eq 5 9 = false → R.eq 5 25 = false → R.eq 5 26 = false → R.eq 9 25 = false → R.eq 9 26 = false → R.eq 25 26 = false → False := hr4_of hnorain 2 3 4 7 5 rfl
  have hr9983 : R.eq 19 25 = false → R.eq 19 23 = false → R.eq 19 5 = false → R.eq 25 23 = false → R.eq 25 5 = false → R.eq 23 5 = false → False := hr4_of hnorain 6 4 7 2 3 rfl
  have hr10005 : R.eq 25 27 = false → R.eq 25 20 = false → R.eq 25 12 = false → R.eq 27 20 = false → R.eq 27 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 4 7 6 5 2 rfl
  have hr10009 : R.eq 25 27 = false → R.eq 25 20 = false → R.eq 25 11 = false → R.eq 27 20 = false → R.eq 27 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 4 7 6 5 1 rfl
  have hr10014 : R.eq 9 25 = false → R.eq 9 27 = false → R.eq 9 20 = false → R.eq 25 27 = false → R.eq 25 20 = false → R.eq 27 20 = false → False := hr4_of hnorain 3 4 7 6 5 rfl
  have hr9907 : R.eq 13 9 = false → R.eq 13 25 = false → R.eq 13 27 = false → R.eq 9 25 = false → R.eq 9 27 = false → R.eq 25 27 = false → False := hr4_of hnorain 5 3 4 7 6 rfl
  have hr9898 : R.eq 25 26 = false → R.eq 25 12 = false → R.eq 25 5 = false → R.eq 26 12 = false → R.eq 26 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 4 7 5 2 3 rfl
  have hr9835 : R.eq 25 27 = false → R.eq 25 20 = false → R.eq 25 13 = false → R.eq 27 20 = false → R.eq 27 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 4 7 6 5 3 rfl
  have hr9965 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 25 = false → R.eq 13 9 = false → R.eq 13 25 = false → R.eq 9 25 = false → False := hr4_of hnorain 6 5 3 4 7 rfl
  have hr9873 : R.eq 9 25 = false → R.eq 9 26 = false → R.eq 9 12 = false → R.eq 25 26 = false → R.eq 25 12 = false → R.eq 26 12 = false → False := hr4_of hnorain 3 4 7 5 2 rfl
  have hr9872 : R.eq 26 14 = false → R.eq 26 8 = false → R.eq 26 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 7 5 4 2 3 rfl
  have c10040 : R.eq 5 25 = false → R.eq 5 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm9963; let u2 := hm10022; hr9871 u0 a0 a1 u2 a2 u1
  have c10044 : R.eq 9 11 = false → R.eq 11 25 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9899; let u2 := hm10022; hr9881 u2 a2 a0 u1 (R.symmF a1) (R.symmF u0)
  have c10049 : R.eq 0 5 = false → R.eq 0 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9877; let u2 := hm9958; hr9893 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10052 : R.eq 8 18 = false → R.eq 8 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9854; let u2 := hm10018; hr9896 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10058 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9883; let u2 := hm9984; hr9906 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10068 : R.eq 4 23 = false → R.eq 4 25 = false → R.eq 5 25 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm10006; let u2 := hm10026; hr9917 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10071 : R.eq 13 19 = false → R.eq 13 25 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9861; let u1 := hm9884; let u2 := hm9899; hr9922 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c10075 : R.eq 14 23 = false → R.eq 20 23 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9901; let u1 := hm10017; let u2 := hm10026; hr9930 (R.symmF u1) a2 a1 u0 a0 (R.symmF u2)
  have c10080 : R.eq 0 23 = false → R.eq 0 25 = false → R.eq 2 25 = false → False := fun a0 a1 a2 => let u0 := hm9933; let u1 := hm9984; let u2 := hm10026; hr9939 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10083 : R.eq 7 18 = false → R.eq 7 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9854; let u2 := hm10018; hr9945 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10084 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9866; let u1 := hm9919; let u2 := hm9958; hr9947 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10088 : R.eq 8 13 = false → R.eq 8 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9884; let u2 := hm9993; hr9954 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10091 : R.eq 7 13 = false → R.eq 7 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9884; let u2 := hm9993; hr9959 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10102 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9958; let u1 := hm10003; let u2 := hm10017; hr9977 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10105 : R.eq 5 25 = false → R.eq 5 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm9899; let u2 := hm10022; hr9981 u0 a0 a1 u2 a2 u1
  have c10106 : R.eq 5 19 = false → R.eq 5 25 = false → R.eq 19 23 = false → False := fun a0 a1 a2 => let u0 := hm9861; let u1 := hm10006; let u2 := hm10026; hr9983 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10123 : R.eq 12 25 = false → R.eq 12 27 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9900; let u1 := hm9942; let u2 := hm9963; hr10005 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c10126 : R.eq 11 25 = false → R.eq 11 27 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9942; let u1 := hm9949; let u2 := hm9963; hr10009 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c10130 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9942; let u1 := hm9963; let u2 := hm10022; hr10014 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c10140 : R.eq 20 25 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9861; let u2 := hm9868; let u3 := hm9884; let u4 := hm9899; let u5 := hm9900; let u6 := hm9919; let u7 := hm9958; let u8 := hm9963; let u9 := hm9964; let u10 := hm9993; let u11 := hm10020; let u12 := hm10022; let u13 := hm10024; let u14 := R.transF1 (R.symm 20 25 a0) u11; let u15 := R.transF1 (R.symm 20 25 a0) u5; let u16 := R.transF1 (R.symm 26 27 a1) u3; let u17 := r4_4 hr9907 (R.symmF u10) u14 u16 u12 u8; let u18 := R.transF1 (R.symm 9 27 u17) u0; let u19 := R.transF1 (R.symm 9 27 u17) u2; let u20 := of_f (fun u_h => c10084 u_h u19 u18); let u21 := R.transF2 (R.symm 5 19 u20) u1; let u22 := R.symm 26 5 (r4_4 hr9898 u4 (R.symmF u15) (R.symmF u21) (R.symmF u9) (R.symmF u13)); let u23 := R.trans 19 5 26 (R.symm 5 19 u20) u22; R.transC u23 a1 u6
  have c10141 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9843; let u1 := hm9865; let u2 := hm9884; let u3 := hm9942; let u4 := hm9950; let u5 := hm9963; let u6 := hm9964; let u7 := hm9980; let u8 := hm9984; let u9 := hm10006; let u10 := hm10020; let u11 := hm10024; let u12 := hm10026; let u13 := hm10033; let u14 := of_t (fun u_h => c10140 u_h a0); let u15 := R.transF1 (R.symm 26 27 a0) u2; let u16 := R.transF1 (R.symm 26 27 a0) u6; let u17 := R.transF1 (R.symm 26 27 a0) u1; let u18 := R.symm 25 13 (r4_2 hr9835 u5 (R.symmF u14) (R.symmF u3) (R.symmF u15) (R.symmF u10)); let u19 := of_f (fun u_h => c10123 u_h u16 u14); let u20 := of_f (fun u_h => c10126 u_h u17 u14); let u21 := R.transF1 (R.symm 13 25 u18) u7; let u22 := R.transF1 (R.symm 12 25 u19) u4; let u23 := R.transF1 (R.symm 12 25 u19) u11; let u24 := R.transF1 (R.symm 11 25 u20) u13; let u25 := of_f (fun u_h => c10080 u_h u24 u22); let u26 := of_f (fun u_h => c10068 u_h u21 u23); R.transC u25 (R.symm 4 23 u26) u0
  have c10142 : R.eq 9 27 = true → R.eq 19 26 = false → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9861; let u2 := hm9868; let u3 := hm9958; let u4 := hm10022; let u5 := of_t (fun u_h => c10141 u_h); let u6 := R.transF2 (R.symm 9 27 a0) (R.symmF u5); let u7 := R.transF1 (R.symm 9 27 a0) u0; let u8 := R.transF1 (R.symm 9 27 a0) u2; let u9 := of_f (fun u_h => c10084 u_h u8 u7); let u10 := R.transF2 (R.symm 5 19 u9) u1; let u11 := of_f (fun u_h => c10105 u10 u_h u6); R.transC (R.symm 5 19 u9) u11 a1
  have c10144 : R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9837; let u2 := hm9868; let u3 := hm9901; let u4 := hm9933; let u5 := hm9958; let u6 := hm9963; let u7 := hm9966; let u8 := hm9984; let u9 := hm10003; let u10 := hm10006; let u11 := hm10017; let u12 := hm10018; let u13 := hm10022; let u14 := hm10023; let u15 := hm10026; let u16 := of_t (fun u_h => c10142 u_h a0); let u17 := of_f (fun u_h => c10130 u_h u16 a1); let u18 := R.transF1 (R.symm 9 20 u17) u0; let u19 := R.transF1 (R.symm 9 20 u17) u2; let u20 := of_f (fun u_h => c10102 u_h u19 u18); let u21 := R.transF2 (R.symm 5 14 u20) u3; let u22 := R.transF2 u20 u10; let u23 := R.transF2 (R.symm 5 14 u20) (R.symmF u14); let u24 := of_f (fun u_h => c10040 u21 u_h u16); let u25 := of_f (fun u_h => c10075 u22 u_h a1); let u26 := R.transF1 (R.symm 5 27 u24) (R.symmF u23); let u27 := R.transF1 (R.symm 5 27 u24) (R.symmF u5); let u28 := R.trans 9 20 23 u17 u25; let u29 := of_f (fun u_h => c10083 u_h u26 u16); let u30 := of_f (fun u_h => c10052 u_h u27 u16); let u31 := R.transF1 (R.symm 7 18 u29) u7; let u32 := R.transF1 u30 u31; let u33 := R.transF1 u30 u1; let u34 := of_f (fun u_h => c10049 u_h u32 u33); let u35 := R.transF2 (R.symm 0 5 u34) u10; let u36 := R.transF1 u28 u35; let u37 := of_f (fun u_h => c10058 u32 u36 u_h); R.transC u37 u28 u4
  have c10145 : R.eq 9 27 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9837; let u2 := hm9868; let u3 := hm9878; let u4 := hm9901; let u5 := hm9933; let u6 := hm9958; let u7 := hm9963; let u8 := hm9966; let u9 := hm9984; let u10 := hm10003; let u11 := hm10006; let u12 := hm10017; let u13 := hm10018; let u14 := hm10022; let u15 := hm10023; let u16 := hm10026; let u17 := of_t (fun u_h => c10141 u_h); let u18 := of_f (fun u_h => c10144 u_h a1); let u19 := of_f (fun u_h => c10130 u_h a0 a1); let u20 := R.transF1 u18 u3; let u21 := R.transF1 (R.symm 9 20 u19) u0; let u22 := R.transF1 (R.symm 9 20 u19) u2; let u23 := of_f (fun u_h => c10102 u_h u22 u21); let u24 := R.transF2 (R.symm 5 14 u23) u4; let u25 := of_f (fun u_h => c10040 u24 u_h a0); let u26 := R.transF2 (R.symm 5 27 u25) (R.symmF u17); let u27 := R.transF2 (R.symm 5 14 u23) u20; let u28 := R.transF2 u23 u11; let u29 := R.transF2 (R.symm 5 14 u23) (R.symmF u15); let u30 := R.transF1 (R.symm 5 27 u25) (R.symmF u29); let u31 := R.transF1 (R.symm 5 27 u25) (R.symmF u6); let u32 := of_f (fun u_h => c10105 u24 u26 u_h); let u33 := of_f (fun u_h => c10106 u27 u24 u_h); let u34 := of_f (fun u_h => c10075 u28 u_h a1); let u35 := of_f (fun u_h => c10083 u_h u30 a0); let u36 := of_f (fun u_h => c10052 u_h u31 a0); let u37 := R.trans 9 26 19 u32 (R.symm 19 26 u18); let u38 := R.transF1 u33 u5; let u39 := R.trans 9 20 23 u19 u34; let u40 := R.transF1 (R.symm 7 18 u35) u8; let u41 := R.transF1 u36 u40; let u42 := R.transF1 u36 u1; let u43 := of_f (fun u_h => c10049 u_h u41 u42); let u44 := R.transF2 (R.symm 0 5 u43) u11; let u45 := R.transF1 u37 u38; let u46 := of_f (fun u_h => c10058 u41 u_h u45); R.transC u46 u39 u44
  have c10146 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9866; let u1 := hm9883; let u2 := hm9889; let u3 := hm9942; let u4 := hm9958; let u5 := hm9966; let u6 := hm9980; let u7 := hm9984; let u8 := hm9993; let u9 := hm10006; let u10 := hm10020; let u11 := hm10022; let u12 := hm10026; let u13 := of_t (fun u_h => c10141 u_h); let u14 := of_f (fun u_h => c10144 u_h a0); let u15 := R.transF1 (R.symm 19 26 u14) u0; let u16 := R.transF1 (R.symm 19 26 u14) u2; let u17 := of_f (fun u_h => c10145 u_h a0); let u18 := R.transF2 (R.symm 9 27 u17) (R.symmF u13); let u19 := of_f (fun u_h => c10091 u_h u16 u18); let u20 := of_f (fun u_h => c10088 u_h u15 u18); let u21 := R.transF1 (R.symm 7 13 u19) u5; let u22 := R.transF1 u20 u21; let u23 := R.transF2 (R.symm 9 27 u17) (R.symmF u3); let u24 := R.transF1 (R.symm 8 13 u20) u1; let u25 := R.transF1 u20 u6; let u26 := of_f (fun u_h => c10049 u_h u22 u25); let u27 := r4_4 hr9965 (R.symmF u10) (R.symmF u23) a0 (R.symmF u8) u11; let u28 := R.transF2 (R.symm 0 5 u26) u9; let u29 := R.transF1 (R.symm 13 25 u27) u21; let u30 := R.transF1 (R.symm 13 25 u27) u24; c10080 u28 u29 u30
  have c10158 : R.eq 9 27 = true → False := fun a0 => let u0 := hm9866; let u1 := hm9889; let u2 := hm9899; let u3 := hm9900; let u4 := hm9949; let u5 := hm9950; let u6 := hm9964; let u7 := hm9966; let u8 := hm9984; let u9 := hm9993; let u10 := hm10022; let u11 := hm10033; let u12 := of_t (fun u_h => c10141 u_h); let u13 := of_f (fun u_h => c10146 u_h); let u14 := R.transF1 (R.symm 20 25 u13) u4; let u15 := R.transF1 (R.symm 20 25 u13) u3; let u16 := of_f (fun u_h => c10142 a0 u_h); let u17 := R.transF1 (R.symm 19 26 u16) u0; let u18 := R.transF2 (R.symm 9 27 a0) (R.symmF u12); let u19 := R.transF1 (R.symm 19 26 u16) u1; let u20 := of_f (fun u_h => c10091 u_h u19 u18); let u21 := of_f (fun u_h => c10044 u_h u14 u18); let u22 := r4_2 hr9873 u10 u18 u2 (R.symmF u15) (R.symmF u6); let u23 := of_f (fun u_h => c10088 u_h u17 u18); let u24 := R.transF1 (R.symm 7 13 u20) u7; let u25 := R.transF1 u21 u11; let u26 := R.transF1 u22 u5; let u27 := R.transF1 u23 u24; c10058 u27 u25 u26
  have c10175 : R.eq 5 25 = false → False := fun a0 => let u0 := hm9899; let u1 := hm9900; let u2 := hm9963; let u3 := hm9964; let u4 := hm10022; let u5 := hm10024; let u6 := of_t (fun u_h => c10141 u_h); let u7 := of_f (fun u_h => c10146 u_h); let u8 := R.transF1 (R.symm 20 25 u7) u1; let u9 := of_t (fun u_h => c10158 u_h); let u10 := of_f (fun u_h => c10040 a0 u_h u9); let u11 := R.symm 26 5 (r4_4 hr9898 u0 (R.symmF u8) (R.symmF a0) (R.symmF u3) (R.symmF u5)); R.transC (R.symm 5 26 u11) u10 u6
  exact let u0 := hm9866; let u1 := hm9878; let u2 := hm9899; let u3 := hm9901; let u4 := hm9919; let u5 := hm9958; let u6 := hm9963; let u7 := hm9993; let u8 := hm10003; let u9 := hm10020; let u10 := hm10022; let u11 := of_f (fun u_h => c10146 u_h); let u12 := R.transF1 (R.symm 20 25 u11) u9; let u13 := of_t (fun u_h => c10158 u_h); let u14 := r4_2 hr9907 (R.symmF u7) u12 u10 u13 u6; let u15 := R.transF2 (R.symm 13 27 u14) (R.symmF u4); let u16 := of_f (fun u_h => c10071 u15 u12 u_h); let u17 := R.transF1 (R.symm 19 26 u16) u0; let u18 := of_f (fun u_h => c10175 u_h); let u19 := R.transF2 (R.symm 5 25 u18) u2; let u20 := R.transF2 (R.symm 5 25 u18) (R.symmF u3); hr9872 (R.symmF u1) (R.symmF u17) (R.symmF u19) (R.symmF u8) (R.symmF u20) (R.symmF u5)

theorem bad24_157 : ¬ PathGood 2 4 (codeToTourney 8 33559040) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 33559040 c
  have hm9858 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm10039 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10048 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm9882 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9887 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm10018 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9875 : R.eq 24 25 = false := R.symmF (hm2_of hnomono 4 7 3 rfl)
  have hm9910 : R.eq 14 25 = false := hm2_of hnomono 5 4 7 rfl
  have hm10037 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9909 : R.eq 25 26 = false := hm2_of hnomono 4 7 5 rfl
  have hm10016 : R.eq 10 26 = false := R.symmF (hm2_of hnomono 7 5 0 rfl)
  have hm10046 : R.eq 9 25 = false := hm2_of hnomono 3 4 7 rfl
  have hm9871 : R.eq 19 25 = false := hm2_of hnomono 6 4 7 rfl
  have hm9894 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9850 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm9911 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm10028 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9943 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm9990 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10050 : R.eq 23 25 = false := R.symmF (hm2_of hnomono 4 7 2 rfl)
  have hm9863 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9901 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm9895 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm10038 : R.eq 12 23 = false := R.symmF (hm2_of hnomono 7 2 5 rfl)
  have hm10047 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9950 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9862 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9955 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm10005 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm9877 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9928 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm10000 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm9834 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9861 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm9958 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9974 : R.eq 25 27 = false := hm2_of hnomono 4 7 6 rfl
  have hm9978 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10003 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10041 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm10042 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm10057 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9849 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9878 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9898 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9973 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9983 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm9986 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9935 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9984 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm9860 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9881 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm9942 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hr9872 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 12 = false → R.eq 18 5 = false → R.eq 18 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 7 6 3 2 5 rfl
  have hr9921 : R.eq 26 14 = false → R.eq 26 8 = false → R.eq 26 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 5 4 2 0 rfl
  have hr9923 : R.eq 20 14 = false → R.eq 20 25 = false → R.eq 20 24 = false → R.eq 14 25 = false → R.eq 14 24 = false → R.eq 25 24 = false → False := hr4_of hnorain 6 5 4 7 3 rfl
  have hr9929 : R.eq 9 25 = false → R.eq 9 26 = false → R.eq 9 10 = false → R.eq 25 26 = false → R.eq 25 10 = false → R.eq 26 10 = false → False := hr4_of hnorain 3 4 7 5 0 rfl
  have hr9931 : R.eq 19 25 = false → R.eq 19 26 = false → R.eq 19 13 = false → R.eq 25 26 = false → R.eq 25 13 = false → R.eq 26 13 = false → False := hr4_of hnorain 6 4 7 5 3 rfl
  have hr9941 : R.eq 27 17 = false → R.eq 27 12 = false → R.eq 27 14 = false → R.eq 17 12 = false → R.eq 17 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 7 6 2 5 4 rfl
  have hr9948 : R.eq 25 23 = false → R.eq 25 2 = false → R.eq 25 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 7 2 1 0 rfl
  have hr9952 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 6 = false → R.eq 18 9 = false → R.eq 18 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 7 6 3 4 0 rfl
  have hr9960 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 25 = false → R.eq 12 14 = false → R.eq 12 25 = false → R.eq 14 25 = false → False := hr4_of hnorain 3 2 5 4 7 rfl
  have hr9966 : R.eq 25 23 = false → R.eq 25 12 = false → R.eq 25 11 = false → R.eq 23 12 = false → R.eq 23 11 = false → R.eq 12 11 = false → False := hr4_of hnorain 4 7 2 5 1 rfl
  have hr9992 : R.eq 17 12 = false → R.eq 17 14 = false → R.eq 17 7 = false → R.eq 12 14 = false → R.eq 12 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 6 2 5 4 1 rfl
  have hr9999 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10006 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 6 = false → R.eq 12 14 = false → R.eq 12 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 2 5 4 0 rfl
  have hr10009 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 25 = false → R.eq 13 9 = false → R.eq 13 25 = false → R.eq 9 25 = false → False := hr4_of hnorain 2 5 3 4 7 rfl
  have hr10013 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 7 6 5 4 0 rfl
  have hr10030 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr10044 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 7 6 4 2 5 rfl
  have hr9918 : R.eq 13 9 = false → R.eq 13 25 = false → R.eq 13 27 = false → R.eq 9 25 = false → R.eq 9 27 = false → R.eq 25 27 = false → False := hr4_of hnorain 5 3 4 7 6 rfl
  have hr9927 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have hr9837 : R.eq 25 27 = false → R.eq 25 20 = false → R.eq 25 13 = false → R.eq 27 20 = false → R.eq 27 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 4 7 6 5 3 rfl
  have hr9831 : R.eq 12 14 = false → R.eq 12 25 = false → R.eq 12 27 = false → R.eq 14 25 = false → R.eq 14 27 = false → R.eq 25 27 = false → False := hr4_of hnorain 2 5 4 7 6 rfl
  have hr9853 : R.eq 25 27 = false → R.eq 25 17 = false → R.eq 25 12 = false → R.eq 27 17 = false → R.eq 27 12 = false → R.eq 17 12 = false → False := hr4_of hnorain 4 7 6 2 5 rfl
  have hr9907 : R.eq 13 5 = false → R.eq 13 2 = false → R.eq 13 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 3 2 1 0 rfl
  have hr9836 : R.eq 25 24 = false → R.eq 25 4 = false → R.eq 25 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 7 3 1 0 rfl
  have hr9977 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 25 = false → R.eq 13 9 = false → R.eq 13 25 = false → R.eq 9 25 = false → False := hr4_of hnorain 6 5 3 4 7 rfl
  have c10065 : R.eq 5 27 = false → R.eq 12 18 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm10039; let u2 := hm10048; hr9872 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10090 : R.eq 1 14 = false → R.eq 1 26 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm9882; let u1 := hm9887; let u2 := hm10018; hr9921 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10092 : R.eq 14 24 = false → R.eq 20 24 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9875; let u1 := hm9910; let u2 := hm10037; hr9923 (R.symmF u2) a2 a1 u1 a0 (R.symmF u0)
  have c10096 : R.eq 9 10 = false → R.eq 10 25 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9909; let u1 := hm10016; let u2 := hm10046; hr9929 u2 a2 a0 u0 (R.symmF a1) (R.symmF u1)
  have c10097 : R.eq 13 19 = false → R.eq 13 25 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9871; let u1 := hm9894; let u2 := hm9909; hr9931 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c10103 : R.eq 12 27 = false → R.eq 14 17 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9911; let u2 := hm10028; hr9941 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10107 : R.eq 0 23 = false → R.eq 0 25 = false → R.eq 2 25 = false → False := fun a0 a1 a2 => let u0 := hm9943; let u1 := hm9990; let u2 := hm10050; hr9948 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10109 : R.eq 6 18 = false → R.eq 6 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9901; let u2 := hm10039; hr9952 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10114 : R.eq 5 14 = false → R.eq 5 25 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9910; let u2 := hm10048; hr9960 u2 a0 a1 u0 a2 u1
  have c10118 : R.eq 11 23 = false → R.eq 11 25 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9895; let u1 := hm10038; let u2 := hm10050; hr9966 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10134 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9911; let u2 := hm10047; hr9992 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10141 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9950; let u1 := hm10037; let u2 := hm10047; hr9999 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10145 : R.eq 5 6 = false → R.eq 6 12 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9862; let u2 := hm10048; hr10006 u2 a2 a0 u0 (R.symmF a1) (R.symmF u1)
  have c10147 : R.eq 9 12 = false → R.eq 12 25 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9955; let u1 := hm10005; let u2 := hm10046; hr10009 u0 (R.symmF a0) a1 (R.symmF u1) a2 u2
  have c10151 : R.eq 6 20 = false → R.eq 6 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9950; let u2 := hm10037; hr10013 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10164 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9882; let u1 := hm10018; let u2 := hm10037; hr10030 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10172 : R.eq 8 27 = false → R.eq 12 19 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9928; let u2 := hm10000; hr10044 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10180 : R.eq 20 25 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9834; let u1 := hm9861; let u2 := hm9887; let u3 := hm9894; let u4 := hm9901; let u5 := hm9928; let u6 := hm9950; let u7 := hm9955; let u8 := hm9958; let u9 := hm9974; let u10 := hm9978; let u11 := hm9990; let u12 := hm10003; let u13 := hm10005; let u14 := hm10037; let u15 := hm10038; let u16 := hm10041; let u17 := hm10042; let u18 := hm10046; let u19 := hm10047; let u20 := hm10048; let u21 := hm10050; let u22 := hm10057; let u23 := R.transF1 (R.symm 20 25 a0) u17; let u24 := R.transF1 (R.symm 20 25 a0) u8; let u25 := R.transF1 (R.symm 26 27 a1) u2; let u26 := R.transF1 (R.symm 26 27 a1) u3; let u27 := r4_4 hr9918 (R.symmF u13) u23 u26 u18 u9; let u28 := R.transF1 (R.symm 9 27 u27) u0; let u29 := R.transF1 a1 u5; let u30 := of_f (fun u_h => c10097 u_h u23 u29); let u31 := R.transF1 (R.symm 9 27 u27) u4; let u32 := of_f (fun u_h => c10151 u_h u31 u25); let u33 := R.transF1 (R.symm 9 27 u27) u1; let u34 := R.transF1 (R.symm 13 19 u30) u7; let u35 := of_f (fun u_h => c10172 u28 u34 u_h); let u36 := R.transF1 (R.symm 12 27 u35) u20; let u37 := R.symm 20 5 (r4_4 hr9927 (R.symmF u6) (R.symmF u26) (R.symmF u36) (R.symmF u17) (R.symmF u12)); let u38 := R.transF2 (R.symm 5 20 u37) (R.symmF u14); let u39 := R.transF1 u35 u31; let u40 := of_f (fun u_h => c10145 u_h u39 u38); let u41 := R.trans 6 20 25 u32 a0; let u42 := of_f (fun u_h => c10141 u_h u33 u25); let u43 := R.transF2 (R.symm 12 27 u35) (R.symmF u9); let u44 := of_f (fun u_h => c10118 u_h u24 u43); let u45 := R.transF1 (R.symm 11 23 u44) u22; let u46 := R.transF1 (R.symm 5 6 u40) u16; let u47 := R.transF1 (R.symm 6 25 u41) u46; let u48 := of_f (fun u_h => c10107 u45 u_h u47); let u49 := R.transF1 (R.symm 7 20 u42) u10; R.transC u48 (R.symm 20 25 a0) u49
  have c10181 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9850; let u1 := hm9887; let u2 := hm9894; let u3 := hm9910; let u4 := hm9950; let u5 := hm9955; let u6 := hm9974; let u7 := hm10003; let u8 := hm10037; let u9 := hm10042; let u10 := hm10048; let u11 := of_t (fun u_h => c10180 u_h a0); let u12 := R.transF1 (R.symm 26 27 a0) u1; let u13 := R.transF1 (R.symm 26 27 a0) u2; let u14 := R.symm 25 13 (r4_2 hr9837 u6 (R.symmF u11) (R.symmF u4) (R.symmF u13) (R.symmF u9)); let u15 := R.transF1 (R.symm 13 25 u14) u5; let u16 := R.transF1 (R.symm 13 25 u14) u7; let u17 := r4_2 hr9831 u0 u15 u3 u12 u6; let u18 := of_f (fun u_h => c10114 u_h u16 u15); let u19 := R.transF1 (R.symm 12 27 u17) u10; let u20 := R.transF2 (R.symm 5 14 u18) u8; hr9927 (R.symmF u4) (R.symmF u13) (R.symmF u19) (R.symmF u9) (R.symmF u20) (R.symmF u7)
  have c10182 : R.eq 13 25 = true → R.eq 14 27 = false → R.eq 20 25 = false → False := fun a0 a1 _ => let u0 := hm9850; let u1 := hm9910; let u2 := hm9950; let u3 := hm9955; let u4 := hm9974; let u5 := hm10003; let u6 := hm10037; let u7 := hm10042; let u8 := hm10048; let u9 := R.transF1 (R.symm 13 25 a0) u3; let u10 := r4_2 hr9831 u0 u9 u1 a1 u4; let u11 := R.transF1 (R.symm 12 27 u10) (R.symmF u3); let u12 := R.transF1 (R.symm 13 25 a0) u5; let u13 := R.transF1 (R.symm 12 27 u10) u8; let u14 := of_f (fun u_h => c10114 u_h u12 u9); let u15 := R.symm 20 5 (r4_4 hr9927 (R.symmF u2) (R.symmF u11) (R.symmF u13) (R.symmF u7) (R.symmF u5)); R.transC (R.symm 5 14 u14) u15 u6
  have c10185 : R.eq 13 27 = false → R.eq 14 27 = true → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9849; let u1 := hm9850; let u2 := hm9871; let u3 := hm9875; let u4 := hm9878; let u5 := hm9898; let u6 := hm9911; let u7 := hm9950; let u8 := hm9973; let u9 := hm9974; let u10 := hm9978; let u11 := hm9983; let u12 := hm9986; let u13 := hm9990; let u14 := hm10003; let u15 := hm10018; let u16 := hm10028; let u17 := hm10041; let u18 := hm10042; let u19 := hm10047; let u20 := R.symm 25 13 (r4_2 hr9837 u9 (R.symmF a2) (R.symmF u7) (R.symmF a0) (R.symmF u18)); let u21 := R.transF2 (R.symm 14 27 a1) (R.symmF u16); let u22 := R.transF1 (R.symm 14 27 a1) u1; let u23 := R.transF1 (R.symm 14 27 a1) u15; let u24 := of_f (fun u_h => c10172 u23 u_h u22); let u25 := R.transF2 (R.symm 12 19 u24) u2; let u26 := R.transF1 u24 u5; let u27 := R.symm 25 17 (r4_1 hr9853 u9 (R.symmF u25) (R.symmF u16) (R.symmF u22) (R.symmF u6)); let u28 := of_f (fun u_h => c10134 u26 u_h u21); let u29 := R.transF1 (R.symm 17 25 u27) u4; let u30 := R.transF1 (R.symm 7 17 u28) u10; let u31 := R.transF1 (R.symm 17 25 u27) u30; let u32 := R.transF1 u20 u31; let u33 := R.transF1 u20 u29; let u34 := R.transF1 (R.symm 13 25 u20) u12; let u35 := R.symm 5 0 (r4_4 hr9907 (R.symmF u14) (R.symmF u33) (R.symmF u32) (R.symmF u17) (R.symmF u13)); let u36 := R.symm 24 0 (r4_4 hr9836 (R.symmF u3) (R.symmF u34) (R.symmF u31) (R.symmF u8) (R.symmF u0)); R.transC (R.symm 0 5 u35) u36 u11
  have c10186 : R.eq 14 27 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9850; let u1 := hm9862; let u2 := hm9935; let u3 := hm10003; let u4 := hm10005; let u5 := hm10018; let u6 := hm10039; let u7 := hm10048; let u8 := R.transF1 (R.symm 14 27 a0) u0; let u9 := R.transF1 (R.symm 14 27 a0) u5; let u10 := of_f (fun u_h => c10172 u9 u_h u8); let u11 := of_f (fun u_h => c10185 u_h a0 a1); let u12 := R.transF1 (R.symm 13 27 u11) u3; let u13 := R.transF1 (R.symm 14 27 a0) u1; let u14 := R.transF1 u10 u2; let u15 := R.transF1 (R.symm 13 27 u11) u4; let u16 := of_f (fun u_h => c10065 u12 u_h u8); let u17 := of_f (fun u_h => c10109 u_h u13 u15); R.transC u17 (R.symm 12 18 u16) u14
  have c10187 : R.eq 14 27 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9901; let u1 := hm9950; let u2 := hm9955; let u3 := hm9974; let u4 := hm9983; let u5 := hm9984; let u6 := hm10003; let u7 := hm10005; let u8 := hm10037; let u9 := hm10042; let u10 := hm10046; let u11 := hm10048; let u12 := of_t (fun u_h => c10182 u_h a0 a1); let u13 := R.symm 20 9 (r4_1 hr9977 (R.symmF u9) a1 (R.symmF u7) u12 u10); let u14 := R.symm 27 13 (r4_4 hr9837 u3 (R.symmF a1) (R.symmF u12) (R.symmF u1) (R.symmF u9)); let u15 := R.transF1 (R.symm 9 20 u13) u0; let u16 := R.transF2 u13 u5; let u17 := R.transF1 (R.symm 13 27 u14) u2; let u18 := R.transF1 (R.symm 13 27 u14) u6; let u19 := of_f (fun u_h => c10151 u15 u_h a0); let u20 := of_f (fun u_h => c10092 u_h u16 a1); let u21 := R.transF1 u19 u18; let u22 := R.transF2 (R.symm 6 27 u19) (R.symmF u17); let u23 := R.transF1 u20 u4; c10145 u21 u22 u23
  have c10188 : R.eq 20 25 = false → False := fun a0 => let u0 := of_t (fun u_h => c10186 u_h a0); c10187 u0 a0
  have c10199 : R.eq 13 27 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9850; let u1 := hm9860; let u2 := hm9871; let u3 := hm9877; let u4 := hm9909; let u5 := hm9910; let u6 := hm9928; let u7 := hm9950; let u8 := hm9955; let u9 := hm9974; let u10 := hm10018; let u11 := hm10028; let u12 := hm10037; let u13 := hm10042; let u14 := of_f (fun u_h => c10188 u_h); let u15 := R.transF2 (R.symm 20 25 u14) u4; let u16 := R.transF1 (R.symm 20 25 u14) u13; let u17 := R.transF2 (R.symm 13 27 a0) (R.symmF u6); let u18 := R.transF1 (R.symm 13 27 a0) u8; let u19 := of_f (fun u_h => c10097 u17 u16 u_h); let u20 := of_f (fun u_h => c10103 u18 u_h a1); let u21 := r4_1 hr9831 u0 u18 u5 a1 u9; let u22 := R.transF2 (R.symm 12 25 u21) (R.symmF u2); let u23 := of_f (fun u_h => c10172 u_h u22 u18); let u24 := R.transF1 (R.symm 19 26 u19) u3; let u25 := R.transF1 u20 u1; let u26 := R.transF2 (R.symm 8 27 u23) (R.symmF u7); let u27 := of_f (fun u_h => c10090 u25 u_h u24); let u28 := of_f (fun u_h => c10164 u25 u_h u26); R.transC (R.symm 1 20 u28) u27 u15
  have c10200 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9834; let u1 := hm9871; let u2 := hm9881; let u3 := hm9942; let u4 := hm9974; let u5 := hm10005; let u6 := hm10016; let u7 := hm10042; let u8 := hm10046; let u9 := of_t (fun u_h => c10181 u_h); let u10 := of_f (fun u_h => c10188 u_h); let u11 := R.transF1 (R.symm 20 25 u10) u3; let u12 := R.transF1 (R.symm 20 25 u10) u7; let u13 := of_t (fun u_h => c10199 u_h a0); let u14 := r4_4 hr9918 (R.symmF u5) u12 u13 u8 u4; let u15 := R.transF2 (R.symm 9 27 u14) (R.symmF u9); let u16 := R.transF1 (R.symm 9 27 u14) u0; let u17 := of_f (fun u_h => c10096 u_h u11 u15); let u18 := R.trans 10 9 27 (R.symm 9 10 u17) u14; let u19 := R.transF2 (R.symm 9 10 u17) u2; let u20 := R.transF1 (R.symm 10 27 u18) (R.symmF u2); let u21 := of_f (fun u_h => c10172 u16 u_h u20); let u22 := R.transF2 (R.symm 12 19 u21) u1; c10147 u19 u22 u12
  exact let u0 := hm9850; let u1 := hm9871; let u2 := hm9878; let u3 := hm9898; let u4 := hm9911; let u5 := hm9958; let u6 := hm9974; let u7 := hm9978; let u8 := hm9990; let u9 := hm10018; let u10 := hm10028; let u11 := hm10038; let u12 := hm10047; let u13 := hm10050; let u14 := hm10057; let u15 := of_f (fun u_h => c10188 u_h); let u16 := R.transF1 (R.symm 20 25 u15) u5; let u17 := of_f (fun u_h => c10200 u_h); let u18 := R.transF2 (R.symm 14 27 u17) (R.symmF u10); let u19 := R.transF1 (R.symm 14 27 u17) u0; let u20 := R.transF1 (R.symm 14 27 u17) u9; let u21 := of_f (fun u_h => c10172 u20 u_h u19); let u22 := R.transF2 (R.symm 12 19 u21) u1; let u23 := R.transF1 u21 u3; let u24 := R.symm 25 17 (r4_1 hr9853 u6 (R.symmF u22) (R.symmF u10) (R.symmF u19) (R.symmF u4)); let u25 := of_f (fun u_h => c10118 u_h u16 u22); let u26 := of_f (fun u_h => c10134 u23 u_h u18); let u27 := R.transF1 (R.symm 17 25 u24) u2; let u28 := R.transF1 (R.symm 11 23 u25) u14; let u29 := R.transF1 (R.symm 7 17 u26) u7; let u30 := of_f (fun u_h => c10107 u28 u_h u27); R.transC u30 (R.symm 17 25 u24) u29

theorem bad24_158 : ¬ PathGood 2 4 (codeToTourney 8 33686016) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 33686016 c
  have hm9879 : R.eq 24 25 = false := R.symmF (hm2_of hnomono 4 7 3 rfl)
  have hm10006 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm10068 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9895 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9900 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm10041 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9876 : R.eq 19 25 = false := hm2_of hnomono 6 4 7 rfl
  have hm9880 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9918 : R.eq 25 26 = false := hm2_of hnomono 4 7 5 rfl
  have hm9923 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm9996 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm9901 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm10029 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9921 : R.eq 14 25 = false := hm2_of hnomono 5 4 7 rfl
  have hm9976 : R.eq 17 23 = false := R.symmF (hm2_of hnomono 7 2 6 rfl)
  have hm10076 : R.eq 23 25 = false := R.symmF (hm2_of hnomono 4 7 2 rfl)
  have hm9917 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm9854 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm9860 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9861 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm10033 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm9858 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm10064 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10071 : R.eq 9 25 = false := hm2_of hnomono 3 4 7 rfl
  have hm9920 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9973 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9995 : R.eq 25 27 = false := hm2_of hnomono 4 7 6 rfl
  have hm9890 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm10061 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9906 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9943 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9963 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm9972 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm9979 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10000 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10019 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10030 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm10069 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm10083 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9848 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9881 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9980 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9994 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm10013 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10072 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9839 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hr9882 : R.eq 25 24 = false → R.eq 25 5 = false → R.eq 25 2 = false → R.eq 24 5 = false → R.eq 24 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 7 3 2 1 rfl
  have hr9896 : R.eq 26 14 = false → R.eq 26 8 = false → R.eq 26 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 5 4 2 1 rfl
  have hr9905 : R.eq 19 25 = false → R.eq 19 26 = false → R.eq 19 11 = false → R.eq 25 26 = false → R.eq 25 11 = false → R.eq 26 11 = false → False := hr4_of hnorain 6 4 7 5 1 rfl
  have hr9924 : R.eq 25 26 = false → R.eq 25 12 = false → R.eq 25 17 = false → R.eq 26 12 = false → R.eq 26 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 4 7 5 2 6 rfl
  have hr9933 : R.eq 25 26 = false → R.eq 25 13 = false → R.eq 25 5 = false → R.eq 26 13 = false → R.eq 26 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 7 5 3 2 rfl
  have hr9948 : R.eq 19 25 = false → R.eq 19 26 = false → R.eq 19 13 = false → R.eq 25 26 = false → R.eq 25 13 = false → R.eq 26 13 = false → False := hr4_of hnorain 6 4 7 5 3 rfl
  have hr9962 : R.eq 14 25 = false → R.eq 14 23 = false → R.eq 14 17 = false → R.eq 25 23 = false → R.eq 25 17 = false → R.eq 23 17 = false → False := hr4_of hnorain 5 4 7 2 6 rfl
  have hr9983 : R.eq 26 12 = false → R.eq 26 17 = false → R.eq 26 19 = false → R.eq 12 17 = false → R.eq 12 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 7 5 2 6 4 rfl
  have hr9986 : R.eq 26 14 = false → R.eq 26 8 = false → R.eq 26 17 = false → R.eq 14 8 = false → R.eq 14 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 7 5 4 2 6 rfl
  have hr9987 : R.eq 17 18 = false → R.eq 17 9 = false → R.eq 17 7 = false → R.eq 18 9 = false → R.eq 18 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 2 6 3 4 1 rfl
  have hr9997 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr10009 : R.eq 17 18 = false → R.eq 17 9 = false → R.eq 17 25 = false → R.eq 18 9 = false → R.eq 18 25 = false → R.eq 9 25 = false → False := hr4_of hnorain 2 6 3 4 7 rfl
  have hr10034 : R.eq 17 19 = false → R.eq 17 25 = false → R.eq 17 26 = false → R.eq 19 25 = false → R.eq 19 26 = false → R.eq 25 26 = false → False := hr4_of hnorain 2 6 4 7 5 rfl
  have hr10043 : R.eq 25 27 = false → R.eq 25 20 = false → R.eq 25 12 = false → R.eq 27 20 = false → R.eq 27 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 4 7 6 5 2 rfl
  have hr10052 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 25 = false → R.eq 20 14 = false → R.eq 20 25 = false → R.eq 14 25 = false → False := hr4_of hnorain 2 6 5 4 7 rfl
  have hr10065 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 2 6 4 1 rfl
  have hr9934 : R.eq 13 9 = false → R.eq 13 25 = false → R.eq 13 27 = false → R.eq 9 25 = false → R.eq 9 27 = false → R.eq 25 27 = false → False := hr4_of hnorain 5 3 4 7 6 rfl
  have hr9857 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 3 4 1 0 rfl
  have hr9835 : R.eq 25 24 = false → R.eq 25 4 = false → R.eq 25 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 7 3 1 0 rfl
  have hr9999 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 25 = false → R.eq 13 9 = false → R.eq 13 25 = false → R.eq 9 25 = false → False := hr4_of hnorain 6 5 3 4 7 rfl
  have hr9836 : R.eq 25 27 = false → R.eq 25 20 = false → R.eq 25 13 = false → R.eq 27 20 = false → R.eq 27 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 4 7 6 5 3 rfl
  have hr9833 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have c10092 : R.eq 2 24 = false → R.eq 2 25 = false → R.eq 5 25 = false → False := fun a0 a1 a2 => let u0 := hm9879; let u1 := hm10006; let u2 := hm10068; hr9882 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10097 : R.eq 2 14 = false → R.eq 2 26 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm9895; let u1 := hm9900; let u2 := hm10041; hr9896 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10102 : R.eq 11 19 = false → R.eq 11 25 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9876; let u1 := hm9880; let u2 := hm9918; hr9905 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c10112 : R.eq 12 25 = false → R.eq 17 25 = false → R.eq 17 26 = false → False := fun a0 a1 a2 => let u0 := hm9918; let u1 := hm9923; let u2 := hm9996; hr9924 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c10120 : R.eq 5 25 = false → R.eq 5 26 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9901; let u1 := hm9918; let u2 := hm10029; hr9933 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10131 : R.eq 13 19 = false → R.eq 13 25 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9876; let u1 := hm9901; let u2 := hm9918; hr9948 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c10140 : R.eq 14 17 = false → R.eq 17 25 = false → R.eq 14 23 = false → False := fun a0 a1 a2 => let u0 := hm9921; let u1 := hm9976; let u2 := hm10076; hr9962 u0 a2 a0 (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10150 : R.eq 12 19 = false → R.eq 17 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9917; let u1 := hm9923; let u2 := hm9996; hr9983 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c10153 : R.eq 8 26 = false → R.eq 14 17 = false → R.eq 17 26 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9895; let u2 := hm10041; hr9986 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) a1 u0
  have c10154 : R.eq 7 17 = false → R.eq 7 18 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9861; let u2 := hm10033; hr9987 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c10161 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm10064; let u2 := hm10068; hr9997 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10168 : R.eq 9 17 = false → R.eq 17 25 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm10033; let u2 := hm10071; hr10009 u1 (R.symmF a0) a1 (R.symmF u0) a2 u2
  have c10185 : R.eq 17 25 = false → R.eq 17 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9876; let u1 := hm9917; let u2 := hm9918; hr10034 u1 a0 a1 u0 a2 u2
  have c10192 : R.eq 12 25 = false → R.eq 12 27 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9920; let u1 := hm9973; let u2 := hm9995; hr10043 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c10200 : R.eq 14 17 = false → R.eq 17 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9890; let u1 := hm9921; let u2 := hm10061; hr10052 u0 (R.symmF a0) a1 (R.symmF u2) a2 u1
  have c10210 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm9906; let u1 := hm9917; let u2 := hm9923; hr10065 u2 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u0)
  have c10222 : R.eq 20 25 = true → R.eq 19 26 = false → False := fun a0 a1 => let u0 := hm9854; let u1 := hm9861; let u2 := hm9890; let u3 := hm9895; let u4 := hm9900; let u5 := hm9906; let u6 := hm9918; let u7 := hm9943; let u8 := hm9963; let u9 := hm9972; let u10 := hm9976; let u11 := hm9979; let u12 := hm9995; let u13 := hm10000; let u14 := hm10019; let u15 := hm10029; let u16 := hm10030; let u17 := hm10033; let u18 := hm10041; let u19 := hm10064; let u20 := hm10068; let u21 := hm10069; let u22 := hm10071; let u23 := hm10076; let u24 := hm10083; let u25 := R.transF1 (R.symm 20 25 a0) u2; let u26 := of_f (fun u_h => c10185 u25 u_h a1); let u27 := R.transF1 u26 u3; let u28 := R.transF1 (R.symm 20 25 a0) u21; let u29 := R.transF1 (R.symm 20 25 a0) u11; let u30 := R.transF1 (R.symm 17 26 u26) (R.symmF u17); let u31 := R.transF1 (R.symm 17 26 u26) u0; let u32 := R.transF1 (R.symm 17 26 u26) u9; let u33 := of_f (fun u_h => c10140 u27 u25 u_h); let u34 := of_f (fun u_h => c10131 u_h u28 a1); let u35 := of_f (fun u_h => c10102 u_h u29 a1); let u36 := of_f (fun u_h => c10120 u_h u32 u28); let u37 := R.transF1 u33 u8; let u38 := R.transF2 (R.symm 13 19 u34) u7; let u39 := R.transF1 u34 u5; let u40 := R.transF1 (R.symm 11 19 u35) u24; let u41 := R.transF2 (R.symm 5 25 u36) u12; let u42 := of_f (fun u_h => c10097 u37 u_h u31); let u43 := r4_4 hr9934 (R.symmF u16) u28 u38 u22 u12; let u44 := R.transF1 u34 u40; let u45 := R.transF2 (R.symm 2 26 u42) (R.symmF u30); let u46 := of_f (fun u_h => c10161 u45 u_h u41); let u47 := R.transF1 (R.symm 2 27 u46) u14; let u48 := R.transF1 u43 u47; hr9857 (R.symmF u16) (R.symmF u39) (R.symmF u44) (R.symmF u1) (R.symmF u48) (R.symmF u13)
  have c10224 : R.eq 17 25 = false → R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9895; let u1 := hm10061; let u2 := of_f (fun u_h => c10185 a0 u_h a1); let u3 := of_f (fun u_h => c10200 u_h a0 a2); R.transC u3 u2 u0
  have c10225 : R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9918; let u1 := hm9923; let u2 := hm9943; let u3 := hm9996; let u4 := of_f (fun u_h => c10224 u_h a0 a1); let u5 := R.transF2 (R.symm 17 25 u4) u0; let u6 := R.transF1 (R.symm 17 25 u4) u1; let u7 := of_f (fun u_h => c10150 u_h u5 a0); let u8 := of_f (fun u_h => c10192 u6 u_h a1); R.transC (R.symm 12 19 u7) u8 u2
  have c10226 : R.eq 13 25 = true → R.eq 19 26 = true → False := fun a0 a1 => let u0 := hm9848; let u1 := hm9879; let u2 := hm9881; let u3 := hm9917; let u4 := hm9921; let u5 := hm9980; let u6 := hm9994; let u7 := hm9996; let u8 := hm10000; let u9 := hm10006; let u10 := hm10013; let u11 := hm10019; let u12 := hm10029; let u13 := hm10041; let u14 := hm10068; let u15 := hm10072; let u16 := R.transF1 (R.symm 19 26 a1) u2; let u17 := R.transF1 (R.symm 19 26 a1) u3; let u18 := of_f (fun u_h => c10153 u16 u_h u17); let u19 := R.transF2 u18 u4; let u20 := R.transF1 (R.symm 14 17 u18) u15; let u21 := of_f (fun u_h => c10112 u_h u19 u17); let u22 := R.transF1 (R.symm 12 25 u21) u5; let u23 := R.transF1 (R.symm 13 25 a0) u10; let u24 := R.transF1 (R.symm 13 25 a0) u12; let u25 := R.transF1 a1 u7; let u26 := of_f (fun u_h => c10210 u_h u20 u25); let u27 := of_f (fun u_h => c10092 u_h u22 u24); let u28 := R.transF1 (R.symm 7 12 u26) u8; let u29 := R.transF1 (R.symm 2 24 u27) u11; let u30 := R.transF1 (R.symm 12 25 u21) u28; hr9835 (R.symmF u1) (R.symmF u23) (R.symmF u30) (R.symmF u6) (R.symmF u29) (R.symmF u0)
  have c10227 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9839; let u1 := hm9848; let u2 := hm9881; let u3 := hm9890; let u4 := hm9917; let u5 := hm9921; let u6 := hm9973; let u7 := hm9980; let u8 := hm9995; let u9 := hm9996; let u10 := hm10000; let u11 := hm10013; let u12 := hm10019; let u13 := hm10029; let u14 := hm10030; let u15 := hm10033; let u16 := hm10041; let u17 := hm10064; let u18 := hm10068; let u19 := hm10069; let u20 := hm10071; let u21 := hm10072; let u22 := of_f (fun u_h => c10225 u_h a0); let u23 := R.transF1 (R.symm 19 26 u22) u4; let u24 := of_t (fun u_h => c10226 u_h u22); let u25 := R.transF1 (R.symm 19 26 u22) u2; let u26 := R.symm 20 9 (r4_1 hr9999 (R.symmF u19) a0 (R.symmF u14) u24 u20); let u27 := R.symm 27 13 (r4_4 hr9836 u8 (R.symmF a0) (R.symmF u24) (R.symmF u6) (R.symmF u19)); let u28 := of_f (fun u_h => c10153 u25 u_h u23); let u29 := R.transF2 (R.symm 9 20 u26) (R.symmF u3); let u30 := R.transF1 (R.symm 13 27 u27) u11; let u31 := R.transF1 (R.symm 13 27 u27) u13; let u32 := R.transF2 u28 u5; let u33 := of_f (fun u_h => c10112 u_h u32 u23); let u34 := R.transF1 (R.symm 14 17 u28) u21; let u35 := of_f (fun u_h => c10168 u29 u32 u_h); let u36 := R.transF1 (R.symm 12 25 u33) u7; let u37 := of_f (fun u_h => c10154 u34 u_h u29); let u38 := R.transF1 u35 u36; let u39 := R.transF1 (R.symm 7 18 u37) u10; let u40 := of_f (fun u_h => c10161 u38 u_h u31); let u41 := R.symm 27 0 (r4_2 hr9833 (R.symmF u17) (R.symmF u30) (R.symmF u0) (R.symmF u39) (R.symmF u1)); R.transC u41 (R.symm 2 27 u40) u12
  exact let u0 := hm9890; let u1 := hm9917; let u2 := hm9920; let u3 := hm9996; let u4 := of_f (fun u_h => c10227 u_h); let u5 := of_f (fun u_h => c10222 u4 u_h); let u6 := R.transF1 (R.symm 20 25 u4) u0; let u7 := R.transF1 (R.symm 20 25 u4) u2; let u8 := R.transF1 (R.symm 19 26 u5) u1; c10112 u7 u6 u8

theorem bad24_159 : ¬ PathGood 2 4 (codeToTourney 8 33816832) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 33816832 c
  have hm9837 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9862 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm9893 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9855 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm9873 : R.eq 19 25 = false := hm2_of hnomono 6 4 7 rfl
  have hm9897 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9914 : R.eq 25 26 = false := hm2_of hnomono 4 7 5 rfl
  have hm10023 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm9851 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm10012 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10063 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9832 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm9918 : R.eq 14 25 = false := hm2_of hnomono 5 4 7 rfl
  have hm10059 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9901 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9970 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9917 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm10021 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9880 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10015 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10050 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9877 : R.eq 24 25 = false := R.symmF (hm2_of hnomono 4 7 3 rfl)
  have hm9881 : R.eq 18 24 = false := R.symmF (hm2_of hnomono 7 3 6 rfl)
  have hm9835 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9885 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9939 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9961 : R.eq 8 25 = false := hm2_of hnomono 2 4 7 rfl
  have hm9987 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm9993 : R.eq 25 27 = false := hm2_of hnomono 4 7 6 rfl
  have hm9995 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10026 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9856 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm9985 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9992 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9997 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10005 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm10062 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm10066 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr9870 : R.eq 26 14 = false → R.eq 26 9 = false → R.eq 26 18 = false → R.eq 14 9 = false → R.eq 14 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 7 5 4 3 6 rfl
  have hr9874 : R.eq 18 19 = false → R.eq 18 25 = false → R.eq 18 26 = false → R.eq 19 25 = false → R.eq 19 26 = false → R.eq 25 26 = false → False := hr4_of hnorain 3 6 4 7 5 rfl
  have hr9947 : R.eq 19 25 = false → R.eq 19 26 = false → R.eq 19 13 = false → R.eq 25 26 = false → R.eq 25 13 = false → R.eq 26 13 = false → False := hr4_of hnorain 6 4 7 5 3 rfl
  have hr9875 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr9909 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 25 = false → R.eq 20 14 = false → R.eq 20 25 = false → R.eq 14 25 = false → False := hr4_of hnorain 3 6 5 4 7 rfl
  have hr9922 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 25 = false → R.eq 18 19 = false → R.eq 18 25 = false → R.eq 19 25 = false → False := hr4_of hnorain 5 3 6 4 7 rfl
  have hr9975 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 3 6 4 1 rfl
  have hr9989 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 6 5 3 1 rfl
  have hr10006 : R.eq 18 20 = false → R.eq 18 12 = false → R.eq 18 8 = false → R.eq 20 12 = false → R.eq 20 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 3 6 5 2 4 rfl
  have hr10017 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr10028 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr10068 : R.eq 25 24 = false → R.eq 25 18 = false → R.eq 25 20 = false → R.eq 24 18 = false → R.eq 24 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 4 7 3 6 5 rfl
  have hr9854 : R.eq 19 25 = false → R.eq 19 26 = false → R.eq 19 12 = false → R.eq 25 26 = false → R.eq 25 12 = false → R.eq 26 12 = false → False := hr4_of hnorain 6 4 7 5 2 rfl
  have hr9852 : R.eq 12 8 = false → R.eq 12 25 = false → R.eq 12 27 = false → R.eq 8 25 = false → R.eq 8 27 = false → R.eq 25 27 = false → False := hr4_of hnorain 5 2 4 7 6 rfl
  have hr9976 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr9841 : R.eq 25 27 = false → R.eq 25 20 = false → R.eq 25 13 = false → R.eq 27 20 = false → R.eq 27 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 4 7 6 5 3 rfl
  have hr9848 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have c10090 : R.eq 9 26 = false → R.eq 14 18 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9862; let u2 := hm9893; hr9870 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c10091 : R.eq 13 19 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9873; let u2 := hm9897; let u3 := hm9914; let u4 := hm10023; let u5 := r4_1 hr9874 u0 a1 u1 a2 u3; let u6 := R.transF1 (R.symm 18 25 u5) u4; hr9947 u1 a2 (R.symmF a0) u3 (R.symmF u6) (R.symmF u2)
  have c10092 : R.eq 18 25 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9873; let u2 := hm9914; hr9874 u0 a0 a1 u1 a2 u2
  have c10093 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm10012; let u2 := hm10063; hr9875 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10110 : R.eq 14 18 = false → R.eq 18 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9918; let u2 := hm10059; hr9909 u0 (R.symmF a0) a1 (R.symmF u2) a2 u1
  have c10118 : R.eq 13 19 = false → R.eq 13 25 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9873; let u2 := hm10023; hr9922 u2 a0 a1 u0 a2 u1
  have c10150 : R.eq 13 25 = false → R.eq 18 25 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9897; let u1 := hm9914; let u2 := hm10023; let u3 := of_f (fun u_h => c10092 a1 a2 u_h); let u4 := of_f (fun u_h => c10118 u_h a0 a1); R.transC u4 u3 u0
  have c10154 : R.eq 7 13 = false → R.eq 7 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9901; let u2 := hm10023; hr9975 u2 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u1)
  have c10164 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9970; let u1 := hm10012; let u2 := hm10063; hr9989 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10176 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9917; let u2 := hm10021; hr10006 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10183 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9970; let u2 := hm10059; hr10017 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10191 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm10015; let u2 := hm10050; hr10028 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10218 : R.eq 18 25 = false → R.eq 20 24 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9877; let u2 := hm9881; hr10068 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10232 : R.eq 20 25 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9832; let u1 := hm9835; let u2 := hm9873; let u3 := hm9885; let u4 := hm9893; let u5 := hm9914; let u6 := hm9917; let u7 := hm9939; let u8 := hm9961; let u9 := hm9987; let u10 := hm9993; let u11 := hm9995; let u12 := hm10021; let u13 := hm10023; let u14 := hm10026; let u15 := hm10059; let u16 := hm10063; let u17 := R.transF1 (R.symm 20 25 a0) u0; let u18 := R.transF1 (R.symm 20 25 a0) u6; let u19 := R.transF1 a0 u8; let u20 := R.transF1 a1 u7; let u21 := of_f (fun u_h => c10092 u17 u_h u20); let u22 := R.symm 19 12 (r4_2 hr9854 u2 u20 u5 (R.symmF u18) (R.symmF u11)); let u23 := R.transF1 u21 u11; let u24 := R.transF2 (R.symm 12 19 u22) u7; let u25 := of_f (fun u_h => c10176 u_h u19 u23); let u26 := r4_4 hr9852 (R.symmF u12) u18 u24 u8 u10; let u27 := R.transF1 (R.symm 26 27 a1) u4; let u28 := R.transF2 (R.symm 8 18 u25) (R.symmF u13); let u29 := R.symm 20 5 (r4_1 hr9976 (R.symmF u16) (R.symmF u19) (R.symmF u14) (R.symmF u28) u9); let u30 := R.transF1 (R.symm 8 27 u26) (R.symmF u1); let u31 := of_f (fun u_h => c10183 u_h u30 u27); R.transC u29 (R.symm 9 20 u31) u3
  have c10233 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9893; let u1 := hm9897; let u2 := hm9914; let u3 := hm9918; let u4 := hm9939; let u5 := hm9970; let u6 := hm9993; let u7 := hm10023; let u8 := hm10059; let u9 := hm10063; let u10 := of_t (fun u_h => c10232 u_h a0); let u11 := R.transF1 a0 u4; let u12 := R.transF1 (R.symm 26 27 a0) u1; let u13 := R.symm 25 13 (r4_2 hr9841 u6 (R.symmF u10) (R.symmF u5) (R.symmF u12) (R.symmF u9)); let u14 := R.transF1 (R.symm 13 25 u13) (R.symmF u7); let u15 := of_f (fun u_h => c10092 u14 u_h u11); let u16 := of_f (fun u_h => c10110 u_h u14 u10); R.transC u16 u15 u0
  have c10234 : R.eq 18 25 = false → R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9893; let u1 := hm9914; let u2 := hm9918; let u3 := hm10059; let u4 := of_f (fun u_h => c10092 a0 u_h a1); let u5 := of_f (fun u_h => c10110 u_h a0 a2); R.transC u5 u4 u0
  have c10235 : R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9897; let u1 := hm9914; let u2 := hm9939; let u3 := hm9970; let u4 := hm9993; let u5 := hm10023; let u6 := hm10063; let u7 := of_f (fun u_h => c10234 u_h a0 a1); let u8 := R.transF2 (R.symm 18 25 u7) u1; let u9 := R.transF1 (R.symm 18 25 u7) u5; let u10 := of_f (fun u_h => c10091 u_h u8 a0); let u11 := R.symm 27 13 (r4_4 hr9841 u4 (R.symmF a1) (R.symmF u9) (R.symmF u3) (R.symmF u6)); R.transC (R.symm 13 19 u10) u11 u2
  have c10236 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9851; let u1 := hm9855; let u2 := hm9856; let u3 := hm9893; let u4 := hm9897; let u5 := hm9918; let u6 := hm9961; let u7 := hm9970; let u8 := hm9985; let u9 := hm9987; let u10 := hm9992; let u11 := hm9993; let u12 := hm9997; let u13 := hm10005; let u14 := hm10012; let u15 := hm10023; let u16 := hm10026; let u17 := hm10050; let u18 := hm10062; let u19 := hm10063; let u20 := hm10066; let u21 := of_f (fun u_h => c10235 u_h a0); let u22 := R.transF1 u21 u4; let u23 := R.transF1 (R.symm 19 26 u21) u1; let u24 := R.transF1 (R.symm 19 26 u21) u8; let u25 := of_f (fun u_h => c10090 u24 u_h u23); let u26 := R.transF2 u25 u5; let u27 := of_f (fun u_h => c10118 u22 u_h u26); let u28 := R.transF1 (R.symm 14 18 u25) u20; let u29 := of_f (fun u_h => c10218 u26 u_h a0); let u30 := R.transF2 (R.symm 13 25 u27) u11; let u31 := R.transF1 u27 u6; let u32 := of_f (fun u_h => c10154 u_h u28 u22); let u33 := R.transF1 u29 u10; let u34 := R.transF1 u29 u13; let u35 := R.transF1 (R.symm 7 13 u32) u12; let u36 := of_f (fun u_h => c10164 u33 u_h u30); let u37 := R.symm 27 5 (r4_2 hr9848 (R.symmF u7) (R.symmF u30) (R.symmF u19) (R.symmF u34) (R.symmF u16)); let u38 := R.symm 20 8 (r4_2 hr9976 (R.symmF u19) (R.symmF u34) (R.symmF u16) (R.symmF u31) u9); let u39 := of_f (fun u_h => c10093 u35 u_h u33); let u40 := R.transF1 (R.symm 4 27 u36) u0; let u41 := R.transF1 (R.symm 5 27 u37) u18; let u42 := R.transF1 (R.symm 8 20 u38) (R.symmF u2); let u43 := R.transF2 (R.symm 0 20 u39) (R.symmF u42); c10191 u43 u40 u41
  exact let u0 := hm9832; let u1 := hm9873; let u2 := hm9897; let u3 := hm9914; let u4 := hm9917; let u5 := hm9939; let u6 := hm9961; let u7 := hm9993; let u8 := hm9995; let u9 := hm10021; let u10 := hm10023; let u11 := hm10063; let u12 := of_t (fun u_h => c10233 u_h); let u13 := of_f (fun u_h => c10236 u_h); let u14 := R.transF1 (R.symm 20 25 u13) u0; let u15 := R.transF1 (R.symm 20 25 u13) u11; let u16 := R.transF1 (R.symm 20 25 u13) u4; let u17 := R.transF1 u13 u6; let u18 := of_f (fun u_h => c10118 u_h u15 u14); let u19 := of_f (fun u_h => c10150 u15 u14 u_h); let u20 := R.transF2 u18 u2; let u21 := R.transF2 (R.symm 18 26 u19) u12; let u22 := R.transF1 u19 u8; let u23 := R.symm 19 12 (r4_2 hr9854 u1 u20 u3 (R.symmF u16) (R.symmF u8)); let u24 := of_f (fun u_h => c10176 u_h u17 u22); let u25 := R.transF2 (R.symm 12 19 u23) u5; let u26 := R.transF2 (R.symm 8 18 u24) u21; hr9852 (R.symmF u9) u16 u25 u6 u26 u7

theorem bad24_160 : ¬ PathGood 2 4 (codeToTourney 8 67108864) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67108864 c
  have hm9857 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9868 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9883 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9846 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9923 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9951 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9905 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9847 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9911 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9864 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9866 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9873 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9893 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9833 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9948 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9921 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm9950 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9852 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9949 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9952 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9898 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9953 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9928 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9861 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9867 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9882 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9915 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9933 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9942 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9940 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9841 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hr9858 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 7 = false → R.eq 27 19 = false → R.eq 27 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 7 6 4 1 rfl
  have hr9860 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr9863 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 9 = false → R.eq 27 19 = false → R.eq 27 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 7 6 4 3 rfl
  have hr9870 : R.eq 26 24 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 7 3 1 0 rfl
  have hr9881 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 7 6 4 3 2 rfl
  have hr9890 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 8 = false → R.eq 26 25 = false → R.eq 26 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 6 5 7 4 2 rfl
  have hr9903 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr9907 : R.eq 26 24 = false → R.eq 26 5 = false → R.eq 26 2 = false → R.eq 24 5 = false → R.eq 24 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 7 3 2 1 rfl
  have hr9914 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr9925 : R.eq 26 25 = false → R.eq 26 9 = false → R.eq 26 5 = false → R.eq 25 9 = false → R.eq 25 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 5 7 4 3 2 rfl
  have hr9929 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9931 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr9932 : R.eq 9 5 = false → R.eq 9 2 = false → R.eq 9 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 3 2 1 0 rfl
  have hr9856 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 9 = false → R.eq 26 25 = false → R.eq 26 9 = false → R.eq 25 9 = false → False := hr4_of hnorain 6 5 7 4 3 rfl
  have hr9831 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 26 25 = false → R.eq 26 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 6 5 7 4 1 rfl
  have hr9849 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 8 = false → R.eq 27 19 = false → R.eq 27 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 7 6 4 2 rfl
  have hr9887 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 6 5 4 2 rfl
  have hr9834 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have c9963 : R.eq 7 26 = false → R.eq 7 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9868; let u2 := hm9883; hr9858 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c9965 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9923; let u2 := hm9951; hr9860 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c9966 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9883; let u2 := hm9905; hr9863 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c9968 : R.eq 0 24 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9847; let u2 := hm9911; hr9870 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c9976 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9864; let u1 := hm9883; let u2 := hm9905; hr9881 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c9979 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9866; let u1 := hm9873; let u2 := hm9893; hr9890 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c9983 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9864; let u2 := hm9948; hr9903 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c9986 : R.eq 2 24 = false → R.eq 2 26 = false → R.eq 5 26 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9921; let u2 := hm9950; hr9907 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c9992 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9949; let u2 := hm9950; hr9914 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c9998 : R.eq 5 25 = false → R.eq 5 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9864; let u1 := hm9873; let u2 := hm9952; hr9925 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10000 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9898; let u2 := hm9948; hr9929 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10002 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9898; let u1 := hm9948; let u2 := hm9953; hr9931 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10003 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9864; let u1 := hm9928; let u2 := hm9950; hr9932 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10017 : R.eq 19 26 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9861; let u1 := hm9866; let u2 := hm9867; let u3 := hm9868; let u4 := hm9873; let u5 := hm9882; let u6 := hm9893; let u7 := hm9905; let u8 := hm9915; let u9 := hm9923; let u10 := hm9933; let u11 := hm9942; let u12 := hm9950; let u13 := hm9951; let u14 := hm9952; let u15 := R.transF1 (R.symm 19 26 a0) u7; let u16 := R.symm 20 9 (r4_2 hr9856 u1 a1 (R.symmF u4) (R.symmF u15) (R.symmF u14)); let u17 := R.transF1 (R.symm 19 26 a0) u3; let u18 := R.transF1 (R.symm 19 26 a0) u0; let u19 := R.transF1 (R.symm 9 20 u16) u5; let u20 := R.symm 20 7 (r4_2 hr9831 u1 a1 (R.symmF u4) (R.symmF u17) (R.symmF u11)); let u21 := of_f (fun u_h => c9979 u_h u18 a1); let u22 := R.transF1 (R.symm 7 20 u20) u8; let u23 := R.transF1 (R.symm 8 20 u21) u2; let u24 := R.transF1 u16 u22; let u25 := of_f (fun u_h => c9965 u_h u22 u19); let u26 := R.transF1 u16 u23; let u27 := of_f (fun u_h => c10003 u_h u24 u26); R.transC (R.symm 0 5 u27) u25 u10
  have c10018 : R.eq 25 27 = true → False := fun a0 => let u0 := hm9857; let u1 := hm9861; let u2 := hm9864; let u3 := hm9866; let u4 := hm9867; let u5 := hm9868; let u6 := hm9882; let u7 := hm9883; let u8 := hm9898; let u9 := hm9905; let u10 := hm9911; let u11 := hm9915; let u12 := hm9921; let u13 := hm9928; let u14 := hm9940; let u15 := hm9948; let u16 := hm9950; let u17 := hm9952; let u18 := hm9953; let u19 := R.transF1 a0 u8; let u20 := of_t (fun u_h => c10017 u_h u19); let u21 := R.transF1 (R.symm 25 27 a0) u17; let u22 := of_f (fun u_h => c9966 u_h u21 u20); let u23 := R.transF2 (R.symm 9 26 u22) (R.symmF u3); let u24 := R.transF1 (R.symm 9 26 u22) u6; let u25 := R.transF1 (R.symm 9 26 u22) u2; let u26 := of_f (fun u_h => c10000 u23 u21 u_h); let u27 := R.transF1 (R.symm 14 27 u26) u18; let u28 := R.transF1 (R.symm 14 27 u26) u14; let u29 := of_f (fun u_h => c9963 u_h u27 u20); let u30 := R.symm 26 8 (r4_2 hr9849 u0 (R.symmF u20) (R.symmF u7) (R.symmF u28) (R.symmF u1)); let u31 := R.transF1 (R.symm 7 26 u29) u11; let u32 := R.transF1 (R.symm 8 26 u30) u4; let u33 := of_f (fun u_h => c9968 u_h u31 u24); let u34 := of_f (fun u_h => c9986 u_h u32 u25); R.transC u33 (R.symm 2 24 u34) u13
  have c10019 : R.eq 9 26 = true → R.eq 19 26 = false → False := fun a0 a1 => let u0 := hm9857; let u1 := hm9861; let u2 := hm9864; let u3 := hm9866; let u4 := hm9867; let u5 := hm9868; let u6 := hm9882; let u7 := hm9883; let u8 := hm9911; let u9 := hm9915; let u10 := hm9921; let u11 := hm9928; let u12 := hm9940; let u13 := hm9948; let u14 := hm9950; let u15 := hm9953; let u16 := R.transF2 (R.symm 9 26 a0) u0; let u17 := R.transF2 (R.symm 9 26 a0) (R.symmF u3); let u18 := of_f (fun u_h => c10000 u17 u16 u_h); let u19 := R.transF1 (R.symm 9 26 a0) u6; let u20 := R.transF1 (R.symm 9 26 a0) u2; let u21 := R.transF1 (R.symm 14 27 u18) u15; let u22 := R.transF1 (R.symm 14 27 u18) u12; let u23 := of_f (fun u_h => c9963 u_h u21 a1); let u24 := R.symm 26 8 (r4_2 hr9849 u0 (R.symmF a1) (R.symmF u7) (R.symmF u22) (R.symmF u1)); let u25 := R.transF1 (R.symm 7 26 u23) u9; let u26 := R.transF1 (R.symm 8 26 u24) u4; let u27 := of_f (fun u_h => c9968 u_h u25 u19); let u28 := of_f (fun u_h => c9986 u_h u26 u20); R.transC u27 (R.symm 2 24 u28) u11
  have c10020 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9866; let u1 := hm9873; let u2 := hm9883; let u3 := hm9898; let u4 := hm9905; let u5 := hm9952; let u6 := of_t (fun u_h => c10017 u_h a0); let u7 := of_t (fun u_h => c10019 u_h u6); let u8 := of_f (fun u_h => c9966 u7 u_h u6); let u9 := R.symm 20 9 (r4_2 hr9856 u0 a0 (R.symmF u1) (R.symmF u7) (R.symmF u5)); R.transC (R.symm 9 20 u9) u8 u3
  have c10030 : R.eq 9 27 = true → False := fun a0 => let u0 := hm9833; let u1 := hm9841; let u2 := hm9846; let u3 := hm9864; let u4 := hm9867; let u5 := hm9882; let u6 := hm9893; let u7 := hm9898; let u8 := hm9915; let u9 := hm9928; let u10 := hm9940; let u11 := hm9942; let u12 := hm9948; let u13 := hm9949; let u14 := hm9950; let u15 := hm9953; let u16 := of_f (fun u_h => c10020 u_h); let u17 := R.transF1 u16 u6; let u18 := R.transF1 u16 u11; let u19 := R.transF1 (R.symm 9 27 a0) (R.symmF u0); let u20 := R.transF1 (R.symm 9 27 a0) u5; let u21 := R.transF1 (R.symm 9 27 a0) u3; let u22 := R.symm 27 8 (r4_2 hr9887 (R.symmF u7) (R.symmF u19) (R.symmF u12) (R.symmF u17) (R.symmF u10)); let u23 := of_f (fun u_h => c10002 u18 u_h u19); let u24 := R.transF1 (R.symm 8 27 u22) u4; let u25 := R.transF1 (R.symm 7 27 u23) u8; let u26 := of_f (fun u_h => c9992 u_h u24 u21); let u27 := R.symm 18 0 (r4_4 hr9834 (R.symmF u13) (R.symmF u20) (R.symmF u25) (R.symmF u1) (R.symmF u2)); R.transC u27 (R.symm 2 18 u26) u9
  have c10041 : R.eq 19 26 = false → False := fun a0 => let u0 := hm9883; let u1 := hm9905; let u2 := of_t (fun u_h => c10030 u_h); let u3 := of_t (fun u_h => c10019 u_h a0); c9966 u3 u2 a0
  have c10052 : R.eq 5 26 = false → False := fun a0 => let u0 := hm9883; let u1 := hm9905; let u2 := hm9952; let u3 := of_t (fun u_h => c10018 u_h); let u4 := of_t (fun u_h => c10030 u_h); let u5 := of_f (fun u_h => c10041 u_h); let u6 := R.transF1 (R.symm 19 26 u5) u1; let u7 := R.transF1 u5 a0; let u8 := of_f (fun u_h => c9998 u_h a0 u6); let u9 := of_f (fun u_h => c9976 u7 u_h u4); R.transC (R.symm 5 25 u8) u9 u3
  exact let u0 := hm9857; let u1 := hm9866; let u2 := hm9948; let u3 := hm9952; let u4 := of_f (fun u_h => c10020 u_h); let u5 := R.transF1 u4 u3; let u6 := of_t (fun u_h => c10030 u_h); let u7 := of_f (fun u_h => c10000 u5 u6 u_h); let u8 := R.transF2 (R.symm 14 27 u7) (R.symmF u0); let u9 := of_f (fun u_h => c10052 u_h); let u10 := R.transF2 (R.symm 5 26 u9) (R.symmF u1); let u11 := R.transF2 (R.symm 5 26 u9) (R.symmF u8); c9983 u11 u10 u5

theorem bad24_161 : ¬ PathGood 2 4 (codeToTourney 8 67109120) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67109120 c
  have hm9860 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9874 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9894 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9848 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9941 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9972 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9917 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9831 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9893 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9897 : R.eq 8 23 = false := R.symmF (hm2_of hnomono 7 2 4 rfl)
  have hm9850 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9925 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9856 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9919 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm9970 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9867 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9937 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm9834 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9969 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9903 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm9947 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9965 : R.eq 23 26 = false := R.symmF (hm2_of hnomono 5 7 2 rfl)
  have hm9886 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9913 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9883 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9974 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9908 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9975 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9864 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9967 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9852 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm9870 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9930 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9951 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9953 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9962 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9843 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hr9861 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 7 = false → R.eq 27 19 = false → R.eq 27 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 7 6 4 1 rfl
  have hr9863 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr9866 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 9 = false → R.eq 27 19 = false → R.eq 27 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 7 6 4 3 rfl
  have hr9875 : R.eq 23 8 = false → R.eq 23 9 = false → R.eq 23 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 7 2 4 3 1 rfl
  have hr9877 : R.eq 26 24 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 7 3 1 0 rfl
  have hr9879 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 7 6 3 2 4 rfl
  have hr9892 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 7 6 4 3 2 rfl
  have hr9906 : R.eq 26 24 = false → R.eq 26 5 = false → R.eq 26 8 = false → R.eq 24 5 = false → R.eq 24 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 5 7 3 2 4 rfl
  have hr9914 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr9928 : R.eq 26 23 = false → R.eq 26 2 = false → R.eq 26 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 7 2 1 0 rfl
  have hr9933 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr9943 : R.eq 26 25 = false → R.eq 26 9 = false → R.eq 26 5 = false → R.eq 25 9 = false → R.eq 25 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 5 7 4 3 2 rfl
  have hr9948 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9950 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr9954 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr9859 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 9 = false → R.eq 26 25 = false → R.eq 26 9 = false → R.eq 25 9 = false → False := hr4_of hnorain 6 5 7 4 3 rfl
  have hr9832 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 26 25 = false → R.eq 26 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 6 5 7 4 1 rfl
  have hr9912 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr9835 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have c9985 : R.eq 7 26 = false → R.eq 7 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9874; let u2 := hm9894; hr9861 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c9987 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9941; let u2 := hm9972; hr9863 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c9988 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9894; let u2 := hm9917; hr9866 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c9993 : R.eq 4 8 = false → R.eq 4 23 = false → R.eq 9 23 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9893; let u2 := hm9897; hr9875 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c9995 : R.eq 0 24 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9850; let u2 := hm9925; hr9877 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c9997 : R.eq 5 27 = false → R.eq 8 18 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9856; let u1 := hm9919; let u2 := hm9970; hr9879 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10007 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9894; let u2 := hm9917; hr9892 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10012 : R.eq 5 26 = false → R.eq 8 24 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9919; let u2 := hm9937; hr9906 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10013 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9867; let u2 := hm9969; hr9914 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10024 : R.eq 0 23 = false → R.eq 0 26 = false → R.eq 2 26 = false → False := fun a0 a1 a2 => let u0 := hm9903; let u1 := hm9947; let u2 := hm9965; hr9928 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10028 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9886; let u1 := hm9913; let u2 := hm9947; hr9933 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10033 : R.eq 5 25 = false → R.eq 5 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9883; let u2 := hm9974; hr9943 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10036 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9908; let u2 := hm9969; hr9948 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10038 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9908; let u1 := hm9969; let u2 := hm9975; hr9950 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10040 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9864; let u1 := hm9947; let u2 := hm9967; hr9954 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10056 : R.eq 19 26 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9852; let u2 := hm9860; let u3 := hm9867; let u4 := hm9870; let u5 := hm9874; let u6 := hm9883; let u7 := hm9893; let u8 := hm9897; let u9 := hm9908; let u10 := hm9917; let u11 := hm9919; let u12 := hm9930; let u13 := hm9941; let u14 := hm9947; let u15 := hm9951; let u16 := hm9953; let u17 := hm9962; let u18 := hm9965; let u19 := hm9967; let u20 := hm9972; let u21 := hm9974; let u22 := R.transF1 (R.symm 19 26 a0) u10; let u23 := R.symm 20 9 (r4_2 hr9859 u4 a1 (R.symmF u6) (R.symmF u22) (R.symmF u21)); let u24 := R.transF1 (R.symm 19 26 a0) u5; let u25 := R.transF1 (R.symm 9 20 u23) u7; let u26 := R.transF1 (R.symm 9 20 u23) u0; let u27 := R.transF1 (R.symm 9 20 u23) u3; let u28 := R.symm 20 7 (r4_2 hr9832 u4 a1 (R.symmF u6) (R.symmF u24) (R.symmF u17)); let u29 := R.symm 13 8 (r4_4 hr9912 (R.symmF u20) (R.symmF u27) (R.symmF u26) (R.symmF u16) u11); let u30 := R.transF1 (R.symm 7 20 u28) u12; let u31 := R.transF2 u29 u8; let u32 := R.transF2 u29 u1; let u33 := R.transF1 (R.symm 8 13 u29) (R.symmF u15); let u34 := of_f (fun u_h => c9987 u_h u30 u25); let u35 := R.transF2 (R.symm 0 13 u34) u31; let u36 := R.transF2 (R.symm 0 13 u34) u32; let u37 := R.transF2 (R.symm 0 13 u34) (R.symmF u33); let u38 := of_f (fun u_h => c10028 u37 u30 u_h); let u39 := R.transF2 (R.symm 2 20 u38) u4; let u40 := R.transF2 (R.symm 2 20 u38) u9; let u41 := of_f (fun u_h => c10024 u35 u_h u39); let u42 := of_f (fun u_h => c10040 u36 u_h u40); R.transC (R.symm 0 26 u41) u42 u2
  have c10057 : R.eq 25 27 = true → False := fun a0 => let u0 := hm9831; let u1 := hm9848; let u2 := hm9852; let u3 := hm9860; let u4 := hm9867; let u5 := hm9870; let u6 := hm9874; let u7 := hm9893; let u8 := hm9894; let u9 := hm9897; let u10 := hm9908; let u11 := hm9917; let u12 := hm9919; let u13 := hm9925; let u14 := hm9930; let u15 := hm9937; let u16 := hm9947; let u17 := hm9951; let u18 := hm9965; let u19 := hm9967; let u20 := hm9969; let u21 := hm9974; let u22 := hm9975; let u23 := R.transF1 a0 u10; let u24 := of_t (fun u_h => c10056 u_h u23); let u25 := R.transF1 (R.symm 25 27 a0) u21; let u26 := of_f (fun u_h => c9988 u_h u25 u24); let u27 := R.transF2 (R.symm 9 26 u26) (R.symmF u5); let u28 := R.transF1 (R.symm 9 26 u26) u7; let u29 := R.transF2 (R.symm 9 26 u26) (R.symmF u18); let u30 := R.transF1 (R.symm 9 26 u26) u0; let u31 := R.transF1 (R.symm 9 26 u26) u4; let u32 := of_f (fun u_h => c10036 u27 u25 u_h); let u33 := of_f (fun u_h => c10012 u31 u_h u30); let u34 := R.transF1 (R.symm 14 27 u32) u22; let u35 := R.transF1 (R.symm 8 24 u33) (R.symmF u2); let u36 := R.transF1 (R.symm 8 24 u33) (R.symmF u17); let u37 := R.transF1 u33 u13; let u38 := of_f (fun u_h => c9985 u_h u34 u24); let u39 := of_f (fun u_h => c9993 u37 u_h u29); let u40 := R.transF1 (R.symm 7 26 u38) u14; let u41 := R.transF1 (R.symm 4 23 u39) u1; let u42 := of_f (fun u_h => c9995 u_h u40 u28); let u43 := of_f (fun u_h => c10024 u41 u40 u_h); let u44 := R.transF2 (R.symm 0 24 u42) (R.symmF u35); let u45 := R.transF2 (R.symm 0 24 u42) (R.symmF u36); let u46 := R.transF2 (R.symm 2 26 u43) u3; let u47 := R.transF2 (R.symm 2 26 u43) (R.symmF u5); let u48 := of_f (fun u_h => c10040 u44 u_h u46); let u49 := of_f (fun u_h => c10028 u45 u_h u47); R.transC (R.symm 0 20 u49) u48 u10
  have c10058 : R.eq 9 26 = true → R.eq 19 26 = false → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9848; let u2 := hm9852; let u3 := hm9860; let u4 := hm9867; let u5 := hm9870; let u6 := hm9874; let u7 := hm9893; let u8 := hm9894; let u9 := hm9897; let u10 := hm9908; let u11 := hm9919; let u12 := hm9925; let u13 := hm9930; let u14 := hm9937; let u15 := hm9947; let u16 := hm9951; let u17 := hm9965; let u18 := hm9967; let u19 := hm9969; let u20 := hm9975; let u21 := R.transF2 (R.symm 9 26 a0) u3; let u22 := R.transF2 (R.symm 9 26 a0) (R.symmF u5); let u23 := of_f (fun u_h => c10036 u22 u21 u_h); let u24 := R.transF1 (R.symm 9 26 a0) u7; let u25 := R.transF2 (R.symm 9 26 a0) (R.symmF u17); let u26 := R.transF1 (R.symm 9 26 a0) u0; let u27 := R.transF1 (R.symm 9 26 a0) u4; let u28 := R.transF1 (R.symm 14 27 u23) u20; let u29 := of_f (fun u_h => c10012 u27 u_h u26); let u30 := of_f (fun u_h => c9985 u_h u28 a1); let u31 := R.transF1 (R.symm 8 24 u29) (R.symmF u2); let u32 := R.transF1 (R.symm 8 24 u29) (R.symmF u16); let u33 := R.transF1 u29 u12; let u34 := R.transF1 (R.symm 7 26 u30) u13; let u35 := of_f (fun u_h => c9993 u33 u_h u25); let u36 := of_f (fun u_h => c9995 u_h u34 u24); let u37 := R.transF1 (R.symm 4 23 u35) u1; let u38 := of_f (fun u_h => c10024 u37 u34 u_h); let u39 := R.transF2 (R.symm 2 26 u38) u3; let u40 := R.transF2 (R.symm 0 24 u36) (R.symmF u31); let u41 := of_f (fun u_h => c10040 u40 u_h u39); let u42 := R.transF2 (R.symm 0 24 u36) (R.symmF u32); let u43 := R.transF2 (R.symm 2 26 u38) (R.symmF u5); let u44 := of_f (fun u_h => c10028 u42 u_h u43); R.transC (R.symm 0 20 u44) u41 u10
  have c10059 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9870; let u1 := hm9883; let u2 := hm9894; let u3 := hm9908; let u4 := hm9917; let u5 := hm9974; let u6 := of_t (fun u_h => c10056 u_h a0); let u7 := of_t (fun u_h => c10058 u_h u6); let u8 := of_f (fun u_h => c9988 u7 u_h u6); let u9 := R.symm 20 9 (r4_2 hr9859 u0 a0 (R.symmF u1) (R.symmF u7) (R.symmF u5)); R.transC (R.symm 9 20 u9) u8 u3
  have c10068 : R.eq 9 27 = true → False := fun a0 => let u0 := hm9831; let u1 := hm9834; let u2 := hm9843; let u3 := hm9848; let u4 := hm9852; let u5 := hm9860; let u6 := hm9867; let u7 := hm9870; let u8 := hm9893; let u9 := hm9897; let u10 := hm9908; let u11 := hm9919; let u12 := hm9930; let u13 := hm9947; let u14 := hm9951; let u15 := hm9962; let u16 := hm9965; let u17 := hm9967; let u18 := hm9969; let u19 := hm9970; let u20 := hm9975; let u21 := of_f (fun u_h => c10059 u_h); let u22 := R.transF1 u21 u15; let u23 := R.transF1 (R.symm 9 27 a0) (R.symmF u1); let u24 := R.transF1 (R.symm 9 27 a0) u8; let u25 := R.transF1 (R.symm 9 27 a0) u0; let u26 := R.transF1 (R.symm 9 27 a0) u6; let u27 := of_f (fun u_h => c10038 u22 u_h u23); let u28 := of_f (fun u_h => c9997 u26 u_h u25); let u29 := R.transF1 (R.symm 7 27 u27) u12; let u30 := R.transF2 u28 u9; let u31 := R.transF1 (R.symm 8 18 u28) (R.symmF u4); let u32 := R.transF1 (R.symm 8 18 u28) (R.symmF u14); let u33 := R.symm 18 0 (r4_4 hr9835 (R.symmF u19) (R.symmF u24) (R.symmF u29) (R.symmF u2) (R.symmF u3)); let u34 := R.transF2 (R.symm 0 18 u33) u30; let u35 := R.transF2 (R.symm 0 18 u33) (R.symmF u31); let u36 := R.transF2 (R.symm 0 18 u33) (R.symmF u32); let u37 := of_f (fun u_h => c10040 u35 u29 u_h); let u38 := R.transF2 (R.symm 2 27 u37) (R.symmF u5); let u39 := R.transF2 (R.symm 2 27 u37) (R.symmF u10); let u40 := of_f (fun u_h => c10024 u34 u_h u38); let u41 := of_f (fun u_h => c10028 u36 u_h u39); R.transC (R.symm 0 20 u41) u40 u7
  have c10078 : R.eq 19 26 = false → False := fun a0 => let u0 := hm9894; let u1 := hm9917; let u2 := of_t (fun u_h => c10068 u_h); let u3 := of_t (fun u_h => c10058 u_h a0); c9988 u3 u2 a0
  have c10088 : R.eq 5 26 = false → False := fun a0 => let u0 := hm9894; let u1 := hm9917; let u2 := hm9974; let u3 := of_t (fun u_h => c10057 u_h); let u4 := of_t (fun u_h => c10068 u_h); let u5 := of_f (fun u_h => c10078 u_h); let u6 := R.transF1 (R.symm 19 26 u5) u1; let u7 := R.transF1 u5 a0; let u8 := of_f (fun u_h => c10033 u_h a0 u6); let u9 := of_f (fun u_h => c10007 u7 u_h u4); R.transC (R.symm 5 25 u8) u9 u3
  exact let u0 := hm9860; let u1 := hm9870; let u2 := hm9969; let u3 := hm9974; let u4 := of_f (fun u_h => c10059 u_h); let u5 := R.transF1 u4 u3; let u6 := of_t (fun u_h => c10068 u_h); let u7 := of_f (fun u_h => c10036 u5 u6 u_h); let u8 := R.transF2 (R.symm 14 27 u7) (R.symmF u0); let u9 := of_f (fun u_h => c10088 u_h); let u10 := R.transF2 (R.symm 5 26 u9) (R.symmF u1); let u11 := R.transF2 (R.symm 5 26 u9) (R.symmF u8); c10013 u11 u10 u5

theorem bad24_162 : ¬ PathGood 2 4 (codeToTourney 8 67117088) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67117088 c
  have hm9862 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9890 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9909 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9956 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9836 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hm9888 : R.eq 13 26 = false := hm2_of hnomono 3 5 7 rfl
  have hm9896 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9847 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9848 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9960 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9992 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm9899 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9944 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10022 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9883 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9927 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm9979 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10006 : R.eq 23 26 = false := R.symmF (hm2_of hnomono 5 7 2 rfl)
  have hm9834 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm10016 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10021 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9875 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10007 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9966 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm10004 : R.eq 5 23 = false := R.symmF (hm2_of hnomono 7 2 3 rfl)
  have hm9926 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9947 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm9958 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9971 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm9991 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm9999 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm10020 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9845 : R.eq 3 24 = false := R.symmF (hm2_of hnomono 7 3 0 rfl)
  have hm9874 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9887 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9908 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9964 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9998 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9917 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9884 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9941 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm10002 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hr9864 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 7 = false → R.eq 27 19 = false → R.eq 27 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 7 6 4 1 rfl
  have hr9876 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 9 = false → R.eq 27 19 = false → R.eq 27 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 7 6 4 3 rfl
  have hr9885 : R.eq 13 26 = false → R.eq 13 25 = false → R.eq 13 6 = false → R.eq 26 25 = false → R.eq 26 6 = false → R.eq 25 6 = false → False := hr4_of hnorain 3 5 7 4 0 rfl
  have hr9892 : R.eq 26 24 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 7 3 1 0 rfl
  have hr9913 : R.eq 9 13 = false → R.eq 9 26 = false → R.eq 9 27 = false → R.eq 13 26 = false → R.eq 13 27 = false → R.eq 26 27 = false → False := hr4_of hnorain 4 3 5 7 6 rfl
  have hr9930 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 6 5 2 3 rfl
  have hr9959 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 6 = false → R.eq 26 25 = false → R.eq 26 6 = false → R.eq 25 6 = false → False := hr4_of hnorain 6 5 7 4 0 rfl
  have hr9963 : R.eq 26 23 = false → R.eq 26 2 = false → R.eq 26 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 7 2 1 0 rfl
  have hr9981 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9987 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr9993 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr10014 : R.eq 26 23 = false → R.eq 26 5 = false → R.eq 26 3 = false → R.eq 23 5 = false → R.eq 23 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 5 7 2 3 0 rfl
  have hr9915 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 6 5 4 2 rfl
  have hr9851 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 8 = false → R.eq 27 19 = false → R.eq 27 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 7 6 4 2 rfl
  have hr9860 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 9 = false → R.eq 26 25 = false → R.eq 26 9 = false → R.eq 25 9 = false → False := hr4_of hnorain 6 5 7 4 3 rfl
  have hr9867 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 4 = false → R.eq 17 5 = false → R.eq 17 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 7 6 2 3 1 rfl
  have c10036 : R.eq 7 26 = false → R.eq 7 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9890; let u2 := hm9909; hr9864 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10040 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9909; let u2 := hm9956; hr9876 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10042 : R.eq 6 13 = false → R.eq 6 26 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9888; let u2 := hm9896; hr9885 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10044 : R.eq 0 24 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9848; let u2 := hm9960; hr9892 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10061 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9888; let u2 := hm9992; hr9913 u2 a0 a1 u1 a2 u0
  have c10070 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9899; let u1 := hm9944; let u2 := hm10022; hr9930 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10085 : R.eq 6 20 = false → R.eq 6 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9883; let u2 := hm9896; hr9959 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10088 : R.eq 0 23 = false → R.eq 0 26 = false → R.eq 2 26 = false → False := fun a0 a1 a2 => let u0 := hm9927; let u1 := hm9979; let u2 := hm10006; hr9963 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10099 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9944; let u2 := hm10016; hr9981 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10104 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9944; let u1 := hm10016; let u2 := hm10021; hr9987 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10107 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9875; let u1 := hm9979; let u2 := hm10007; hr9993 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10120 : R.eq 3 23 = false → R.eq 3 26 = false → R.eq 5 26 = false → False := fun a0 a1 a2 => let u0 := hm9966; let u1 := hm10004; let u2 := hm10006; hr10014 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10134 : R.eq 19 26 = true → R.eq 25 27 = true → False := fun a0 a1 => let u0 := hm9926; let u1 := hm9944; let u2 := hm9947; let u3 := hm9956; let u4 := hm9958; let u5 := hm9971; let u6 := hm9991; let u7 := hm9992; let u8 := hm9999; let u9 := hm10016; let u10 := hm10020; let u11 := hm10022; let u12 := R.transF1 (R.symm 19 26 a0) u3; let u13 := R.transF1 (R.symm 25 27 a1) u10; let u14 := of_f (fun u_h => c10061 u12 u13 u_h); let u15 := R.transF1 (R.symm 13 27 u14) (R.symmF u5); let u16 := R.transF1 (R.symm 25 27 a1) u0; let u17 := R.symm 20 8 (r4_4 hr9915 (R.symmF u1) (R.symmF u15) (R.symmF u16) (R.symmF u9) (R.symmF u8)); let u18 := R.transF1 (R.symm 13 27 u14) u6; let u19 := R.transF1 (R.symm 13 27 u14) u2; let u20 := R.transF1 (R.symm 8 20 u17) u4; c10070 u20 u18 u19
  have c10135 : R.eq 25 27 = true → False := fun a0 => let u0 := hm9845; let u1 := hm9862; let u2 := hm9874; let u3 := hm9883; let u4 := hm9887; let u5 := hm9890; let u6 := hm9908; let u7 := hm9909; let u8 := hm9956; let u9 := hm9958; let u10 := hm9960; let u11 := hm9964; let u12 := hm9979; let u13 := hm9998; let u14 := hm9999; let u15 := hm10006; let u16 := hm10016; let u17 := hm10020; let u18 := hm10021; let u19 := of_t (fun u_h => c10134 u_h a0); let u20 := R.transF1 (R.symm 25 27 a0) u17; let u21 := of_f (fun u_h => c10040 u_h u20 u19); let u22 := R.transF2 (R.symm 9 26 u21) (R.symmF u3); let u23 := R.transF1 (R.symm 9 26 u21) u13; let u24 := R.transF1 (R.symm 9 26 u21) u6; let u25 := of_f (fun u_h => c10099 u22 u20 u_h); let u26 := R.transF1 (R.symm 14 27 u25) u18; let u27 := R.transF1 (R.symm 14 27 u25) u14; let u28 := of_f (fun u_h => c10036 u_h u26 u19); let u29 := R.symm 26 8 (r4_2 hr9851 u1 (R.symmF u19) (R.symmF u7) (R.symmF u27) (R.symmF u2)); let u30 := R.transF1 (R.symm 7 26 u28) u11; let u31 := R.transF1 (R.symm 8 26 u29) u4; let u32 := R.transF1 (R.symm 8 26 u29) u9; let u33 := of_f (fun u_h => c10044 u_h u30 u24); let u34 := of_f (fun u_h => c10088 u_h u30 u31); let u35 := of_f (fun u_h => c10120 u_h u23 u32); let u36 := R.transF2 (R.symm 0 24 u33) (R.symmF u0); R.transC u34 (R.symm 3 23 u35) u36
  have c10136 : R.eq 9 27 = false → R.eq 19 26 = false → False := fun a0 a1 => let u0 := hm9845; let u1 := hm9862; let u2 := hm9874; let u3 := hm9883; let u4 := hm9887; let u5 := hm9890; let u6 := hm9908; let u7 := hm9909; let u8 := hm9956; let u9 := hm9958; let u10 := hm9960; let u11 := hm9964; let u12 := hm9979; let u13 := hm9998; let u14 := hm9999; let u15 := hm10006; let u16 := hm10016; let u17 := hm10021; let u18 := of_f (fun u_h => c10040 u_h a0 a1); let u19 := R.transF2 (R.symm 9 26 u18) (R.symmF u3); let u20 := of_f (fun u_h => c10099 u19 a0 u_h); let u21 := R.transF1 (R.symm 9 26 u18) u13; let u22 := R.transF1 (R.symm 9 26 u18) u6; let u23 := R.transF1 (R.symm 14 27 u20) u17; let u24 := R.transF1 (R.symm 14 27 u20) u14; let u25 := of_f (fun u_h => c10036 u_h u23 a1); let u26 := R.symm 26 8 (r4_2 hr9851 u1 (R.symmF a1) (R.symmF u7) (R.symmF u24) (R.symmF u2)); let u27 := R.transF1 (R.symm 7 26 u25) u11; let u28 := R.transF1 (R.symm 8 26 u26) u4; let u29 := R.transF1 (R.symm 8 26 u26) u9; let u30 := of_f (fun u_h => c10044 u_h u27 u22); let u31 := of_f (fun u_h => c10088 u_h u27 u28); let u32 := of_f (fun u_h => c10120 u_h u21 u29); let u33 := R.transF2 (R.symm 0 24 u30) (R.symmF u0); R.transC u31 (R.symm 3 23 u32) u33
  have c10137 : R.eq 9 27 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9862; let u1 := hm9883; let u2 := hm9896; let u3 := hm9944; let u4 := hm10020; let u5 := R.transF2 (R.symm 9 27 a0) (R.symmF u0); let u6 := R.transF2 (R.symm 9 27 a0) (R.symmF u3); hr9860 u1 a1 (R.symmF u6) (R.symmF u2) (R.symmF u5) (R.symmF u4)
  have c10138 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9888; let u1 := hm9896; let u2 := hm9917; let u3 := hm9944; let u4 := hm9956; let u5 := hm9992; let u6 := of_t (fun u_h => c10135 u_h); let u7 := of_t (fun u_h => c10137 u_h a0); let u8 := of_f (fun u_h => c10136 u7 u_h); let u9 := R.transF1 (R.symm 19 26 u8) u4; let u10 := of_f (fun u_h => c10061 u9 u7 u_h); let u11 := R.transF1 (R.symm 19 26 u8) u2; let u12 := R.transF2 (R.symm 13 27 u10) (R.symmF u3); let u13 := R.transF2 (R.symm 13 27 u10) (R.symmF u6); let u14 := of_f (fun u_h => c10085 u_h u11 a0); let u15 := of_f (fun u_h => c10042 u_h u11 u13); R.transC (R.symm 6 13 u15) u14 u12
  have c10147 : R.eq 9 27 = false → R.eq 9 26 = false → False := fun a0 a1 => let u0 := hm9971; let u1 := hm9992; let u2 := hm10016; let u3 := hm10020; let u4 := of_f (fun u_h => c10138 u_h); let u5 := R.transF1 u4 u3; let u6 := of_f (fun u_h => c10099 u5 a0 u_h); let u7 := of_f (fun u_h => c10061 a1 a0 u_h); R.transC u7 (R.symm 14 27 u6) u0
  have c10148 : R.eq 9 27 = true → False := fun a0 => let u0 := hm9834; let u1 := hm9847; let u2 := hm9884; let u3 := hm9887; let u4 := hm9908; let u5 := hm9926; let u6 := hm9941; let u7 := hm9944; let u8 := hm9958; let u9 := hm9964; let u10 := hm9999; let u11 := hm10002; let u12 := hm10007; let u13 := hm10016; let u14 := hm10021; let u15 := of_f (fun u_h => c10138 u_h); let u16 := R.transF1 u15 u5; let u17 := R.transF1 u15 u11; let u18 := R.transF1 (R.symm 9 27 a0) (R.symmF u0); let u19 := R.transF1 (R.symm 9 27 a0) u4; let u20 := R.symm 27 8 (r4_2 hr9915 (R.symmF u7) (R.symmF u18) (R.symmF u13) (R.symmF u16) (R.symmF u10)); let u21 := of_f (fun u_h => c10104 u17 u_h u18); let u22 := R.transF1 (R.symm 8 27 u20) u3; let u23 := R.transF1 (R.symm 8 27 u20) u8; let u24 := R.transF1 (R.symm 7 27 u21) u9; let u25 := R.symm 17 4 (r4_4 hr9867 (R.symmF u12) (R.symmF u23) (R.symmF u19) (R.symmF u6) (R.symmF u2)); let u26 := of_f (fun u_h => c10107 u_h u24 u22); R.transC u26 (R.symm 4 17 u25) u1
  exact let u0 := hm9956; let u1 := of_t (fun u_h => c10148 u_h); let u2 := of_f (fun u_h => c10147 u1 u_h); let u3 := of_f (fun u_h => c10136 u1 u_h); R.transC u2 (R.symm 19 26 u3) u0

theorem bad24_163 : ¬ PathGood 2 4 (codeToTourney 8 67125248) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67125248 c
  have hm9860 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9878 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9897 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9848 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9945 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9973 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9922 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9851 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9929 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9850 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9887 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm9919 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9872 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9882 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9907 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9943 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm9972 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9940 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9955 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9864 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9867 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9877 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9896 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9934 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9950 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9964 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9974 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9915 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9874 : R.eq 14 26 = false := hm2_of hnomono 4 5 7 rfl
  have hm9889 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm9918 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9983 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9885 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hr9861 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 7 = false → R.eq 27 19 = false → R.eq 27 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 7 6 4 1 rfl
  have hr9863 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr9866 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 9 = false → R.eq 27 19 = false → R.eq 27 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 7 6 4 3 rfl
  have hr9880 : R.eq 26 24 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 7 3 1 0 rfl
  have hr9891 : R.eq 25 14 = false → R.eq 25 12 = false → R.eq 25 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 7 4 5 2 1 rfl
  have hr9905 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 8 = false → R.eq 26 25 = false → R.eq 26 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 6 5 7 4 2 rfl
  have hr9924 : R.eq 26 24 = false → R.eq 26 5 = false → R.eq 26 2 = false → R.eq 24 5 = false → R.eq 24 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 7 3 2 1 rfl
  have hr9953 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 4 5 3 2 rfl
  have hr9859 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 9 = false → R.eq 26 25 = false → R.eq 26 9 = false → R.eq 25 9 = false → False := hr4_of hnorain 6 5 7 4 3 rfl
  have hr9833 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 26 25 = false → R.eq 26 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 6 5 7 4 1 rfl
  have hr9854 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr9853 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 8 = false → R.eq 27 19 = false → R.eq 27 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 7 6 4 2 rfl
  have hr9871 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 4 5 3 1 rfl
  have hr9873 : R.eq 25 14 = false → R.eq 25 11 = false → R.eq 25 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 4 5 1 0 rfl
  have c9986 : R.eq 7 26 = false → R.eq 7 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9878; let u2 := hm9897; hr9861 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c9988 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9945; let u2 := hm9973; hr9863 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c9989 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9897; let u2 := hm9922; hr9866 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c9992 : R.eq 0 24 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9851; let u2 := hm9929; hr9880 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c9998 : R.eq 2 14 = false → R.eq 2 25 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9887; let u2 := hm9919; hr9891 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10007 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9872; let u1 := hm9882; let u2 := hm9907; hr9905 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10016 : R.eq 2 24 = false → R.eq 2 26 = false → R.eq 5 26 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9943; let u2 := hm9972; hr9924 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10035 : R.eq 5 14 = false → R.eq 5 25 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9887; let u1 := hm9940; let u2 := hm9955; hr9953 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10053 : R.eq 19 26 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9864; let u1 := hm9867; let u2 := hm9872; let u3 := hm9877; let u4 := hm9878; let u5 := hm9882; let u6 := hm9896; let u7 := hm9907; let u8 := hm9922; let u9 := hm9934; let u10 := hm9945; let u11 := hm9950; let u12 := hm9955; let u13 := hm9964; let u14 := hm9972; let u15 := hm9973; let u16 := hm9974; let u17 := R.transF1 (R.symm 19 26 a0) u8; let u18 := R.symm 20 9 (r4_2 hr9859 u2 a1 (R.symmF u5) (R.symmF u17) (R.symmF u16)); let u19 := R.transF1 (R.symm 19 26 a0) u4; let u20 := R.symm 20 7 (r4_2 hr9833 u2 a1 (R.symmF u5) (R.symmF u19) (R.symmF u13)); let u21 := R.transF1 (R.symm 19 26 a0) u0; let u22 := of_f (fun u_h => c10007 u_h u21 a1); let u23 := R.transF1 (R.symm 9 20 u18) u6; let u24 := R.transF1 (R.symm 9 20 u18) u1; let u25 := R.transF1 (R.symm 7 20 u20) u9; let u26 := R.transF1 (R.symm 8 20 u22) u3; let u27 := of_f (fun u_h => c9988 u_h u25 u23); let u28 := R.symm 13 2 (r4_4 hr9854 (R.symmF u15) (R.symmF u24) (R.symmF u26) (R.symmF u12) (R.symmF u14)); R.transC u27 (R.symm 2 13 u28) u11
  have c10055 : R.eq 7 26 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9872; let u1 := hm9878; let u2 := hm9882; let u3 := hm9897; let u4 := hm9915; let u5 := hm9964; let u6 := of_t (fun u_h => c10053 u_h a1); let u7 := of_f (fun u_h => c9986 a0 u_h u6); let u8 := R.symm 20 7 (r4_2 hr9833 u0 a1 (R.symmF u2) (R.symmF a0) (R.symmF u5)); R.transC (R.symm 7 20 u8) u7 u4
  have c10056 : R.eq 8 26 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9860; let u1 := hm9864; let u2 := hm9897; let u3 := hm9907; let u4 := hm9915; let u5 := of_t (fun u_h => c10053 u_h a1); let u6 := R.symm 27 8 (r4_4 hr9853 u0 (R.symmF u5) (R.symmF a0) (R.symmF u2) (R.symmF u1)); let u7 := of_f (fun u_h => c10007 u_h a0 a1); R.transC (R.symm 8 20 u7) u6 u4
  have c10057 : R.eq 9 26 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9867; let u1 := hm9877; let u2 := hm9896; let u3 := hm9929; let u4 := hm9934; let u5 := hm9943; let u6 := hm9950; let u7 := hm9972; let u8 := R.transF1 (R.symm 9 26 a0) u2; let u9 := R.transF1 (R.symm 9 26 a0) u0; let u10 := of_f (fun u_h => c10055 u_h a1); let u11 := of_f (fun u_h => c10056 u_h a1); let u12 := R.transF1 (R.symm 7 26 u10) u4; let u13 := of_f (fun u_h => c9992 u_h u12 u8); let u14 := R.transF1 (R.symm 0 24 u13) (R.symmF u6); let u15 := of_f (fun u_h => c10016 u14 u_h u9); R.transC u15 (R.symm 8 26 u11) u1
  have c10058 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9872; let u1 := hm9882; let u2 := hm9897; let u3 := hm9915; let u4 := hm9922; let u5 := hm9974; let u6 := of_t (fun u_h => c10053 u_h a0); let u7 := of_t (fun u_h => c10057 u_h a0); let u8 := of_f (fun u_h => c9989 u7 u_h u6); let u9 := R.symm 20 9 (r4_2 hr9859 u0 a0 (R.symmF u1) (R.symmF u7) (R.symmF u5)); R.transC (R.symm 9 20 u9) u8 u3
  have c10068 : R.eq 5 26 = false → R.eq 0 26 = false → R.eq 2 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 _ => let u0 := hm9874; let u1 := hm9882; let u2 := hm9887; let u3 := hm9929; let u4 := hm9940; let u5 := hm9943; let u6 := hm9945; let u7 := hm9950; let u8 := hm9972; let u9 := hm9973; let u10 := of_f (fun u_h => c10058 u_h); let u11 := R.transF1 (R.symm 20 25 u10) u9; let u12 := of_f (fun u_h => c10016 u_h a2 a0); let u13 := R.transF1 (R.symm 2 24 u12) u7; let u14 := of_f (fun u_h => c9992 u13 a1 u_h); let u15 := R.transF2 (R.symm 4 26 u14) (R.symmF u1); let u16 := R.transF2 (R.symm 4 26 u14) (R.symmF u0); hr9871 (R.symmF u2) (R.symmF u11) (R.symmF u15) (R.symmF u4) (R.symmF u16) (R.symmF u6)
  have c10069 : R.eq 5 26 = true → False := fun a0 => let u0 := hm9874; let u1 := hm9882; let u2 := hm9955; let u3 := hm9973; let u4 := of_f (fun u_h => c10058 u_h); let u5 := R.transF1 (R.symm 20 25 u4) u3; let u6 := R.transF2 (R.symm 5 26 a0) (R.symmF u1); let u7 := R.transF2 (R.symm 5 26 a0) (R.symmF u0); c10035 u7 u6 u5
  have c10070 : R.eq 0 26 = false → R.eq 2 26 = false → False := fun a0 a1 => let u0 := hm9896; let u1 := hm9929; let u2 := hm9943; let u3 := hm9950; let u4 := hm9972; let u5 := of_t (fun u_h => c10069 u_h); let u6 := of_f (fun u_h => c10016 u_h a1 u5); let u7 := of_f (fun u_h => c10068 u5 a0 a1 u_h); let u8 := R.transF1 (R.symm 2 24 u6) u3; let u9 := R.transF1 (R.symm 9 26 u7) u0; c9992 u8 a0 u9
  have c10071 : R.eq 0 26 = true → False := fun a0 => let u0 := hm9874; let u1 := hm9882; let u2 := hm9887; let u3 := hm9889; let u4 := hm9918; let u5 := hm9983; let u6 := of_f (fun u_h => c10058 u_h); let u7 := R.transF1 (R.symm 20 25 u6) u4; let u8 := R.transF2 (R.symm 0 26 a0) (R.symmF u1); let u9 := R.transF2 (R.symm 0 26 a0) (R.symmF u0); hr9873 (R.symmF u2) (R.symmF u7) (R.symmF u8) (R.symmF u3) (R.symmF u9) (R.symmF u5)
  exact let u0 := hm9874; let u1 := hm9882; let u2 := hm9885; let u3 := hm9919; let u4 := of_f (fun u_h => c10058 u_h); let u5 := R.transF1 (R.symm 20 25 u4) u2; let u6 := of_t (fun u_h => c10071 u_h); let u7 := of_f (fun u_h => c10070 u6 u_h); let u8 := R.transF2 (R.symm 2 26 u7) (R.symmF u1); let u9 := R.transF2 (R.symm 2 26 u7) (R.symmF u0); c9998 u9 u8 u5

theorem bad24_164 : ¬ PathGood 2 4 (codeToTourney 8 67125760) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67125760 c
  have hm9837 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9864 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9901 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm9854 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9880 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9963 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm9851 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9965 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9999 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9833 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9875 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9853 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9927 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9872 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9886 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9913 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9996 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9931 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9897 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9937 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9969 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9888 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9952 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9962 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm9978 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm9947 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9894 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9924 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9847 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9860 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9868 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9883 : R.eq 14 26 = false := hm2_of hnomono 4 5 7 rfl
  have hm9959 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9976 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9986 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9988 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9899 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm9863 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm9998 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9936 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10007 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hr9845 : R.eq 18 9 = false → R.eq 18 14 = false → R.eq 18 11 = false → R.eq 9 14 = false → R.eq 9 11 = false → R.eq 14 11 = false → False := hr4_of hnorain 6 3 4 5 1 rfl
  have hr9866 : R.eq 20 26 = false → R.eq 20 24 = false → R.eq 20 9 = false → R.eq 26 24 = false → R.eq 26 9 = false → R.eq 24 9 = false → False := hr4_of hnorain 6 5 7 3 4 rfl
  have hr9871 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr9887 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 3 4 2 0 rfl
  have hr9891 : R.eq 9 14 = false → R.eq 9 12 = false → R.eq 9 1 = false → R.eq 14 12 = false → R.eq 14 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 3 4 5 2 0 rfl
  have hr9902 : R.eq 18 9 = false → R.eq 18 14 = false → R.eq 18 12 = false → R.eq 9 14 = false → R.eq 9 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 6 3 4 5 2 rfl
  have hr9929 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr9941 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 7 6 3 4 5 rfl
  have hr9945 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 6 5 3 1 rfl
  have hr9957 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr9961 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9968 : R.eq 20 26 = false → R.eq 20 24 = false → R.eq 20 5 = false → R.eq 26 24 = false → R.eq 26 5 = false → R.eq 24 5 = false → False := hr4_of hnorain 6 5 7 3 2 rfl
  have hr9984 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 6 5 3 4 2 rfl
  have hr9997 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 7 6 5 3 4 rfl
  have hr10000 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 6 4 2 0 rfl
  have hr10001 : R.eq 20 26 = false → R.eq 20 24 = false → R.eq 20 4 = false → R.eq 26 24 = false → R.eq 26 4 = false → R.eq 24 4 = false → False := hr4_of hnorain 6 5 7 3 1 rfl
  have hr10004 : R.eq 26 25 = false → R.eq 26 8 = false → R.eq 26 1 = false → R.eq 25 8 = false → R.eq 25 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 5 7 4 2 0 rfl
  have hr9953 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 4 5 3 2 0 rfl
  have hr9856 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 8 = false → R.eq 27 19 = false → R.eq 27 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 7 6 4 2 rfl
  have hr9835 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 26 25 = false → R.eq 26 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 6 5 7 4 1 rfl
  have hr9844 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have hr9838 : R.eq 26 27 = false → R.eq 26 18 = false → R.eq 26 9 = false → R.eq 27 18 = false → R.eq 27 9 = false → R.eq 18 9 = false → False := hr4_of hnorain 5 7 6 3 4 rfl
  have hr9852 : R.eq 18 5 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 3 2 1 0 rfl
  have c10010 : R.eq 9 11 = false → R.eq 11 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9864; let u2 := hm9901; hr9845 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c10013 : R.eq 9 20 = false → R.eq 9 26 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9880; let u2 := hm9963; hr9866 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10017 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9965; let u2 := hm9999; hr9871 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10022 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9864; let u2 := hm9875; hr9887 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10024 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9853; let u2 := hm9927; hr9891 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10030 : R.eq 9 12 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9853; let u2 := hm9864; hr9902 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c10049 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9872; let u1 := hm9886; let u2 := hm9913; hr9929 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10056 : R.eq 9 27 = false → R.eq 14 18 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9864; let u2 := hm9996; hr9941 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10060 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9931; let u1 := hm9965; let u2 := hm9999; hr9945 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10069 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9897; let u1 := hm9937; let u2 := hm9969; hr9957 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10072 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9888; let u1 := hm9913; let u2 := hm9952; hr9961 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10073 : R.eq 5 20 = false → R.eq 5 26 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9880; let u2 := hm9962; hr9968 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10086 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9978; let u2 := hm9999; hr9984 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10092 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9931; let u1 := hm9978; let u2 := hm9999; hr9997 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10093 : R.eq 1 19 = false → R.eq 1 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9872; let u1 := hm9875; let u2 := hm9913; hr10000 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10094 : R.eq 4 20 = false → R.eq 4 26 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9880; let u2 := hm9947; hr10001 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10096 : R.eq 1 25 = false → R.eq 1 26 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm9875; let u1 := hm9894; let u2 := hm9924; hr10004 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10101 : R.eq 14 18 = true → R.eq 0 12 = true → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9860; let u2 := hm9868; let u3 := hm9872; let u4 := hm9875; let u5 := hm9880; let u6 := hm9883; let u7 := hm9888; let u8 := hm9894; let u9 := hm9897; let u10 := hm9913; let u11 := hm9924; let u12 := hm9927; let u13 := hm9952; let u14 := hm9959; let u15 := hm9965; let u16 := hm9976; let u17 := hm9978; let u18 := hm9986; let u19 := hm9988; let u20 := hm9996; let u21 := hm9999; let u22 := R.transF1 (R.symm 14 18 a0) a2; let u23 := R.transF1 a0 u1; let u24 := R.transF2 a0 u6; let u25 := R.symm 13 1 (r4_4 hr9953 (R.symmF u14) (R.symmF u23) (R.symmF a2) (R.symmF u16) (R.symmF u19)); let u26 := R.transF2 (R.symm 1 13 u25) (R.symmF u17); let u27 := R.transF1 (R.symm 1 13 u25) (R.symmF u4); let u28 := of_f (fun u_h => c10024 u26 a2 u_h); let u29 := of_f (fun u_h => c10022 u26 u22 u_h); let u30 := R.transF2 (R.symm 9 12 u28) u9; let u31 := R.transF2 (R.symm 8 18 u29) u20; let u32 := R.transF2 (R.symm 8 18 u29) u24; let u33 := of_f (fun u_h => c10086 u27 u_h u30); let u34 := R.symm 26 19 (r4_1 hr9856 u2 (R.symmF u32) (R.symmF u10) (R.symmF u31) (R.symmF u3)); let u35 := R.transF2 u33 u11; let u36 := R.transF1 (R.symm 19 26 u34) u7; let u37 := R.symm 20 7 (r4_2 hr9835 u5 u35 (R.symmF u8) (R.symmF u36) (R.symmF u18)); let u38 := R.transF1 (R.symm 7 20 u37) u13; let u39 := R.transF2 (R.symm 0 12 a1) (R.symmF u12); let u40 := R.transF1 u29 u0; let u41 := R.transF1 (R.symm 8 20 u33) u40; let u42 := of_f (fun u_h => c10017 u_h u38 u41); R.transC u42 (R.symm 1 13 u25) u39
  have c10105 : R.eq 1 14 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9830; let u1 := hm9868; let u2 := hm9883; let u3 := hm9899; let u4 := R.transF2 (R.symm 1 14 a0) a1; let u5 := R.transF2 (R.symm 1 14 a0) u2; let u6 := R.transF2 (R.symm 1 14 a0) u3; let u7 := R.transF2 (R.symm 1 14 a0) u0; let u8 := of_f (fun u_h => c10096 u6 u5 u_h); let u9 := of_f (fun u_h => c10093 u7 u4 u_h); R.transC (R.symm 8 26 u8) u9 u1
  have c10106 : R.eq 14 18 = true → R.eq 1 14 = false → False := fun a0 a1 => let u0 := hm9860; let u1 := hm9868; let u2 := hm9872; let u3 := hm9875; let u4 := hm9880; let u5 := hm9883; let u6 := hm9886; let u7 := hm9888; let u8 := hm9894; let u9 := hm9897; let u10 := hm9913; let u11 := hm9924; let u12 := hm9927; let u13 := hm9952; let u14 := hm9959; let u15 := hm9969; let u16 := hm9976; let u17 := hm9978; let u18 := hm9986; let u19 := hm9988; let u20 := hm9996; let u21 := hm9999; let u22 := of_t (fun u_h => c10101 a0 u_h a1); let u23 := R.transF1 (R.symm 14 18 a0) a1; let u24 := R.transF2 a0 u5; let u25 := R.transF1 a0 u0; let u26 := R.symm 13 1 (r4_4 hr9953 (R.symmF u14) (R.symmF u25) (R.symmF a1) (R.symmF u16) (R.symmF u19)); let u27 := R.transF2 (R.symm 1 13 u26) (R.symmF u17); let u28 := R.transF1 (R.symm 1 13 u26) (R.symmF u3); let u29 := of_f (fun u_h => c10022 u27 u23 u_h); let u30 := of_f (fun u_h => c10024 u27 a1 u_h); let u31 := R.transF2 (R.symm 9 12 u30) u9; let u32 := of_f (fun u_h => c10086 u28 u_h u31); let u33 := R.transF2 (R.symm 8 18 u29) u20; let u34 := R.transF2 (R.symm 8 18 u29) u24; let u35 := R.transF2 u32 u11; let u36 := R.transF1 (R.symm 8 20 u32) u6; let u37 := R.symm 26 19 (r4_1 hr9856 u1 (R.symmF u34) (R.symmF u10) (R.symmF u33) (R.symmF u2)); let u38 := of_f (fun u_h => c10069 u22 u_h u36); let u39 := R.transF1 (R.symm 19 26 u37) u7; let u40 := R.transF1 (R.symm 0 20 u38) (R.symmF u13); hr9835 u4 u35 (R.symmF u40) (R.symmF u8) (R.symmF u39) (R.symmF u18)
  have c10107 : R.eq 14 18 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9833; let u1 := hm9851; let u2 := hm9863; let u3 := hm9868; let u4 := hm9880; let u5 := hm9931; let u6 := hm9947; let u7 := hm9962; let u8 := hm9963; let u9 := hm9965; let u10 := hm9969; let u11 := hm9976; let u12 := hm9978; let u13 := hm9996; let u14 := hm9998; let u15 := hm9999; let u16 := of_f (fun u_h => c10056 u_h a0 a1); let u17 := R.transF2 (R.symm 9 27 u16) (R.symmF u3); let u18 := R.transF2 (R.symm 9 27 u16) (R.symmF u5); let u19 := R.transF1 (R.symm 9 27 u16) u2; let u20 := R.transF1 (R.symm 9 27 u16) (R.symmF u12); let u21 := R.transF1 (R.symm 9 27 u16) u0; let u22 := of_f (fun u_h => c10013 u18 u17 u_h); let u23 := R.transF1 u22 u6; let u24 := R.transF1 u22 u7; let u25 := of_f (fun u_h => c10060 u23 u_h u20); let u26 := R.symm 27 5 (r4_2 hr9844 (R.symmF u5) (R.symmF u20) (R.symmF u15) (R.symmF u24) (R.symmF u11)); let u27 := R.transF1 (R.symm 4 27 u25) u1; let u28 := R.transF1 (R.symm 5 27 u26) u14; let u29 := of_f (fun u_h => c10072 u_h u27 u19); let u30 := of_f (fun u_h => c10049 u_h u28 u21); R.transC u29 (R.symm 2 19 u30) u10
  have c10108 : R.eq 14 27 = false → False := fun a0 => let u0 := of_t (fun u_h => c10105 u_h a0); let u1 := of_f (fun u_h => c10107 u_h a0); c10106 u1 u0
  exact let u0 := hm9837; let u1 := hm9847; let u2 := hm9851; let u3 := hm9860; let u4 := hm9864; let u5 := hm9868; let u6 := hm9880; let u7 := hm9897; let u8 := hm9901; let u9 := hm9936; let u10 := hm9937; let u11 := hm9959; let u12 := hm9963; let u13 := hm9969; let u14 := hm9996; let u15 := hm9998; let u16 := hm9999; let u17 := hm10007; let u18 := of_f (fun u_h => c10108 u_h); let u19 := R.transF2 (R.symm 14 27 u18) (R.symmF u14); let u20 := R.transF1 (R.symm 14 27 u18) u11; let u21 := R.transF1 (R.symm 14 27 u18) u0; let u22 := of_f (fun u_h => c10092 u_h u21 u20); let u23 := R.transF2 (R.symm 9 20 u22) u6; let u24 := R.transF2 u22 u12; let u25 := R.transF2 (R.symm 9 20 u22) (R.symmF u7); let u26 := R.transF2 (R.symm 9 20 u22) (R.symmF u9); let u27 := R.symm 26 18 (r4_1 hr9838 u5 (R.symmF u23) (R.symmF u14) (R.symmF u21) (R.symmF u4)); let u28 := of_f (fun u_h => c10030 u25 u_h u19); let u29 := of_f (fun u_h => c10010 u26 u_h u19); let u30 := R.transF1 (R.symm 18 26 u27) u1; let u31 := R.transF1 (R.symm 18 26 u27) u3; let u32 := R.transF1 (R.symm 12 18 u28) u10; let u33 := R.transF1 (R.symm 11 18 u29) u17; let u34 := of_f (fun u_h => c10094 u_h u30 u24); let u35 := of_f (fun u_h => c10073 u_h u31 u24); let u36 := R.symm 5 0 (r4_4 hr9852 (R.symmF u3) (R.symmF u32) (R.symmF u33) (R.symmF u15) (R.symmF u13)); let u37 := R.transF1 (R.symm 4 20 u34) u2; R.transC u36 u35 u37

theorem bad24_165 : ¬ PathGood 2 4 (codeToTourney 8 67125792) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67125792 c
  have hm9850 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9852 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9969 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9898 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm9997 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm10022 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9981 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9986 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9837 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9875 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm9890 : R.eq 14 26 = false := hm2_of hnomono 4 5 7 rfl
  have hm10009 : R.eq 5 23 = false := R.symmF (hm2_of hnomono 7 2 3 rfl)
  have hm10011 : R.eq 23 26 = false := R.symmF (hm2_of hnomono 5 7 2 rfl)
  have hm9884 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9905 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9941 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9872 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9927 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9966 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9851 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9909 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm10023 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9846 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9867 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm10020 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9907 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9958 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9988 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9889 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9942 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm9833 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9861 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9893 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9897 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9951 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9974 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9984 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm10008 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9911 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm9957 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10031 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9839 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hr9900 : R.eq 26 24 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 7 3 1 0 rfl
  have hr9914 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 6 = false → R.eq 13 9 = false → R.eq 13 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 6 5 3 4 0 rfl
  have hr9916 : R.eq 14 13 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 5 3 1 0 rfl
  have hr10003 : R.eq 26 23 = false → R.eq 26 5 = false → R.eq 26 9 = false → R.eq 23 5 = false → R.eq 23 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 5 7 2 3 4 rfl
  have hr9876 : R.eq 14 26 = false → R.eq 14 23 = false → R.eq 14 5 = false → R.eq 26 23 = false → R.eq 26 5 = false → R.eq 23 5 = false → False := hr4_of hnorain 4 5 7 2 3 rfl
  have hr9922 : R.eq 23 5 = false → R.eq 23 9 = false → R.eq 23 6 = false → R.eq 5 9 = false → R.eq 5 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 7 2 3 4 0 rfl
  have hr9936 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 8 = false → R.eq 26 25 = false → R.eq 26 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 6 5 7 4 2 rfl
  have hr9956 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 7 6 4 2 3 rfl
  have hr9962 : R.eq 25 14 = false → R.eq 25 12 = false → R.eq 25 5 = false → R.eq 14 12 = false → R.eq 14 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 4 5 2 3 rfl
  have hr9970 : R.eq 26 27 = false → R.eq 26 18 = false → R.eq 26 4 = false → R.eq 27 18 = false → R.eq 27 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 7 6 3 1 rfl
  have hr9979 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr10001 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 5 2 3 1 rfl
  have hr10019 : R.eq 26 25 = false → R.eq 26 8 = false → R.eq 26 5 = false → R.eq 25 8 = false → R.eq 25 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 5 7 4 2 3 rfl
  have hr10030 : R.eq 14 26 = false → R.eq 14 23 = false → R.eq 14 2 = false → R.eq 26 23 = false → R.eq 26 2 = false → R.eq 23 2 = false → False := hr4_of hnorain 4 5 7 2 1 rfl
  have hr9835 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 26 25 = false → R.eq 26 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 6 5 7 4 1 rfl
  have hr9856 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 9 = false → R.eq 12 5 = false → R.eq 12 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 6 5 2 3 4 rfl
  have hr9831 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9854 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 8 = false → R.eq 27 19 = false → R.eq 27 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 7 6 4 2 rfl
  have c10055 : R.eq 0 24 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9852; let u2 := hm9969; hr9900 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10065 : R.eq 6 13 = false → R.eq 6 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9898; let u1 := hm9997; let u2 := hm10022; hr9914 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10067 : R.eq 0 13 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9981; let u2 := hm9986; hr9916 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10069 : R.eq 5 14 = false → R.eq 5 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9875; let u2 := hm9890; let u3 := hm10009; let u4 := hm10011; let u5 := R.symm 23 9 (r4_4 hr10003 (R.symmF u4) (R.symmF a1) (R.symmF a2) (R.symmF u3) u1); let u6 := r4_1 hr9876 u2 (R.symmF a0) (R.symmF u4) (R.symmF a1) (R.symmF u3); R.transC u5 (R.symm 14 23 u6) u0
  have c10073 : R.eq 5 6 = false → R.eq 6 23 = false → R.eq 9 23 = false → False := fun a0 a1 a2 => let u0 := hm9875; let u1 := hm9898; let u2 := hm10009; hr9922 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c10083 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9884; let u1 := hm9905; let u2 := hm9941; hr9936 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10095 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9872; let u1 := hm9927; let u2 := hm9966; hr9956 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10099 : R.eq 5 14 = false → R.eq 5 25 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9909; let u2 := hm10023; hr9962 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10105 : R.eq 4 26 = false → R.eq 4 27 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9867; let u2 := hm10020; hr9970 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10112 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9907; let u1 := hm9958; let u2 := hm9988; hr9979 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10127 : R.eq 4 12 = false → R.eq 4 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm9889; let u1 := hm9907; let u2 := hm10023; hr10001 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10129 : R.eq 5 26 = false → R.eq 9 23 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9875; let u1 := hm10009; let u2 := hm10011; hr10003 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10139 : R.eq 5 25 = false → R.eq 5 26 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm9905; let u1 := hm9941; let u2 := hm9966; hr10019 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10146 : R.eq 2 14 = false → R.eq 2 26 = false → R.eq 14 23 = false → False := fun a0 a1 a2 => let u0 := hm9890; let u1 := hm9942; let u2 := hm10011; hr10030 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10148 : R.eq 19 26 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9833; let u1 := hm9850; let u2 := hm9851; let u3 := hm9861; let u4 := hm9872; let u5 := hm9875; let u6 := hm9884; let u7 := hm9890; let u8 := hm9893; let u9 := hm9897; let u10 := hm9905; let u11 := hm9907; let u12 := hm9941; let u13 := hm9951; let u14 := hm9966; let u15 := hm9969; let u16 := hm9974; let u17 := hm9981; let u18 := hm9984; let u19 := hm9986; let u20 := hm9988; let u21 := hm9997; let u22 := hm10008; let u23 := hm10020; let u24 := hm10023; let u25 := R.transF1 (R.symm 19 26 a0) u4; let u26 := of_f (fun u_h => c10083 u_h u25 a1); let u27 := R.transF1 (R.symm 19 26 a0) u9; let u28 := R.transF1 (R.symm 8 20 u26) u8; let u29 := R.transF1 (R.symm 8 20 u26) (R.symmF u0); let u30 := R.transF1 (R.symm 8 20 u26) u14; let u31 := R.symm 20 7 (r4_2 hr9835 u6 a1 (R.symmF u10) (R.symmF u27) (R.symmF u22)); let u32 := R.symm 12 9 (r4_4 hr9856 (R.symmF u11) (R.symmF u30) (R.symmF u29) (R.symmF u24) u5); let u33 := R.transF1 (R.symm 7 20 u31) u16; let u34 := R.transF2 u32 u18; let u35 := R.transF2 u32 u3; let u36 := R.transF2 u32 u21; let u37 := of_f (fun u_h => c10112 u_h u33 u28); let u38 := R.transF2 (R.symm 0 12 u37) u2; let u39 := R.transF2 (R.symm 0 12 u37) u34; let u40 := R.transF2 (R.symm 0 12 u37) u35; let u41 := R.transF1 (R.symm 0 12 u37) (R.symmF u1); let u42 := R.transF2 (R.symm 0 12 u37) u36; let u43 := of_f (fun u_h => c10067 u42 u38 u_h); let u44 := of_f (fun u_h => c10127 u41 u_h u30); let u45 := R.transF2 (R.symm 4 14 u43) u7; let u46 := R.transF2 (R.symm 4 20 u44) u13; let u47 := of_f (fun u_h => c10105 u45 u46 u_h); let u48 := of_f (fun u_h => c10055 u39 u_h u45); R.transC u48 (R.symm 18 26 u47) u40
  have c10150 : R.eq 8 26 = true → False := fun a0 => let u0 := hm9830; let u1 := hm9833; let u2 := hm9837; let u3 := hm9867; let u4 := hm9889; let u5 := hm9893; let u6 := hm9911; let u7 := hm9951; let u8 := hm9957; let u9 := hm9966; let u10 := hm9981; let u11 := hm9986; let u12 := hm9988; let u13 := hm10009; let u14 := hm10011; let u15 := hm10022; let u16 := hm10031; let u17 := R.transF2 (R.symm 8 26 a0) u3; let u18 := R.transF1 (R.symm 8 26 a0) u5; let u19 := R.transF1 (R.symm 8 26 a0) (R.symmF u1); let u20 := R.transF1 (R.symm 8 26 a0) u9; let u21 := of_f (fun u_h => c10069 u_h u20 u19); let u22 := of_f (fun u_h => c10129 u20 u_h u19); let u23 := R.transF1 (R.symm 9 23 u22) (R.symmF u2); let u24 := R.transF2 (R.symm 5 14 u21) u0; let u25 := R.transF1 (R.symm 5 14 u21) u4; let u26 := R.transF2 (R.symm 5 14 u21) (R.symmF u6); let u27 := of_f (fun u_h => c10146 u_h u18 u23); let u28 := of_f (fun u_h => c10095 u24 u_h u17); let u29 := R.transF1 (R.symm 2 14 u27) u12; let u30 := R.trans 14 5 27 (R.symm 5 14 u21) u28; let u31 := R.transF1 (R.symm 5 27 u28) (R.symmF u26); let u32 := of_f (fun u_h => c10067 u_h u29 u25); let u33 := R.transF1 (R.symm 14 27 u30) u29; let u34 := R.transF2 (R.symm 0 13 u32) u15; hr9831 (R.symmF u7) (R.symmF u31) (R.symmF u33) (R.symmF u8) (R.symmF u34) (R.symmF u16)
  have c10151 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9867; let u1 := hm9872; let u2 := hm9927; let u3 := hm9941; let u4 := hm9951; let u5 := of_t (fun u_h => c10150 u_h); let u6 := of_t (fun u_h => c10148 u_h a0); let u7 := of_f (fun u_h => c10083 u_h u5 a0); let u8 := R.symm 27 8 (r4_4 hr9854 u0 (R.symmF u6) (R.symmF u5) (R.symmF u2) (R.symmF u1)); R.transC (R.symm 8 20 u7) u8 u4
  have c10160 : R.eq 5 25 = false → False := fun a0 => let u0 := hm9890; let u1 := hm9907; let u2 := hm10023; let u3 := of_t (fun u_h => c10150 u_h); let u4 := of_f (fun u_h => c10151 u_h); let u5 := R.transF1 (R.symm 20 25 u4) u1; let u6 := of_f (fun u_h => c10139 a0 u_h u3); let u7 := of_f (fun u_h => c10099 u_h a0 u5); R.transC (R.symm 5 14 u7) u6 u0
  exact let u0 := hm9837; let u1 := hm9839; let u2 := hm9875; let u3 := hm9890; let u4 := hm9905; let u5 := hm9909; let u6 := hm9981; let u7 := hm9997; let u8 := hm10009; let u9 := hm10011; let u10 := hm10022; let u11 := of_f (fun u_h => c10151 u_h); let u12 := R.transF1 u11 u1; let u13 := of_f (fun u_h => c10160 u_h); let u14 := R.transF2 (R.symm 5 25 u13) u4; let u15 := R.transF2 (R.symm 5 25 u13) (R.symmF u1); let u16 := R.trans 5 25 20 u13 (R.symm 20 25 u11); let u17 := R.transF2 (R.symm 5 25 u13) (R.symmF u5); let u18 := R.transF1 (R.symm 5 20 u16) (R.symmF u2); let u19 := r4_1 hr9876 u3 (R.symmF u17) (R.symmF u9) (R.symmF u14) (R.symmF u8); let u20 := of_f (fun u_h => c10065 u_h u12 u18); let u21 := R.transF1 (R.symm 14 23 u19) u6; let u22 := R.transF1 (R.symm 14 23 u19) u0; let u23 := R.transF2 (R.symm 6 13 u20) u21; c10073 u15 u23 u22

theorem bad24_166 : ¬ PathGood 2 4 (codeToTourney 8 67129856) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67129856 c
  have hm9839 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9869 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9925 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm9868 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm10015 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm10047 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9859 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9896 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9992 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm9877 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9909 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9935 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9899 : R.eq 14 26 = false := hm2_of hnomono 4 5 7 rfl
  have hm9976 : R.eq 12 26 = false := hm2_of hnomono 2 5 7 rfl
  have hm10050 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm9835 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9904 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm10003 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9988 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9865 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9956 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9960 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm10013 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10044 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9841 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hm9917 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9991 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm9921 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm9884 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm10009 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm9974 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9906 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm10058 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9911 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm9943 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9948 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm10030 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9849 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9855 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9963 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10046 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hr9847 : R.eq 18 9 = false → R.eq 18 14 = false → R.eq 18 11 = false → R.eq 9 14 = false → R.eq 9 11 = false → R.eq 14 11 = false → False := hr4_of hnorain 6 3 4 5 1 rfl
  have hr9870 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 7 = false → R.eq 13 9 = false → R.eq 13 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 6 5 3 4 1 rfl
  have hr9872 : R.eq 20 26 = false → R.eq 20 24 = false → R.eq 20 9 = false → R.eq 26 24 = false → R.eq 26 9 = false → R.eq 24 9 = false → False := hr4_of hnorain 6 5 7 3 4 rfl
  have hr9878 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 7 = false → R.eq 27 19 = false → R.eq 27 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 7 6 4 1 rfl
  have hr9898 : R.eq 9 14 = false → R.eq 9 26 = false → R.eq 9 27 = false → R.eq 14 26 = false → R.eq 14 27 = false → R.eq 26 27 = false → False := hr4_of hnorain 3 4 5 7 6 rfl
  have hr9908 : R.eq 5 12 = false → R.eq 5 26 = false → R.eq 5 27 = false → R.eq 12 26 = false → R.eq 12 27 = false → R.eq 26 27 = false → False := hr4_of hnorain 3 2 5 7 6 rfl
  have hr9929 : R.eq 9 8 = false → R.eq 9 2 = false → R.eq 9 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 3 4 2 1 0 rfl
  have hr9955 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 7 6 4 5 3 rfl
  have hr10045 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 7 6 5 3 4 rfl
  have hr9989 : R.eq 14 26 = false → R.eq 14 27 = false → R.eq 14 18 = false → R.eq 26 27 = false → R.eq 26 18 = false → R.eq 27 18 = false → False := hr4_of hnorain 4 5 7 6 3 rfl
  have hr9973 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 6 = false → R.eq 26 25 = false → R.eq 26 6 = false → R.eq 25 6 = false → False := hr4_of hnorain 6 5 7 4 0 rfl
  have hr10002 : R.eq 20 26 = false → R.eq 20 24 = false → R.eq 20 5 = false → R.eq 26 24 = false → R.eq 26 5 = false → R.eq 24 5 = false → False := hr4_of hnorain 6 5 7 3 2 rfl
  have hr10010 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 4 5 3 2 rfl
  have hr10049 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 7 6 4 2 5 rfl
  have hr10052 : R.eq 20 26 = false → R.eq 20 24 = false → R.eq 20 4 = false → R.eq 26 24 = false → R.eq 26 4 = false → R.eq 24 4 = false → False := hr4_of hnorain 6 5 7 3 1 rfl
  have hr10057 : R.eq 5 12 = false → R.eq 5 11 = false → R.eq 5 0 = false → R.eq 12 11 = false → R.eq 12 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 3 2 5 1 0 rfl
  have hr9846 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have hr9861 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 8 = false → R.eq 27 19 = false → R.eq 27 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 7 6 4 2 rfl
  have hr9915 : R.eq 5 12 = false → R.eq 5 26 = false → R.eq 5 25 = false → R.eq 12 26 = false → R.eq 12 25 = false → R.eq 26 25 = false → False := hr4_of hnorain 3 2 5 7 4 rfl
  have hr9840 : R.eq 26 27 = false → R.eq 26 18 = false → R.eq 26 9 = false → R.eq 27 18 = false → R.eq 27 9 = false → R.eq 18 9 = false → False := hr4_of hnorain 5 7 6 3 4 rfl
  have c10060 : R.eq 9 11 = false → R.eq 11 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9839; let u1 := hm9869; let u2 := hm9925; hr9847 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c10062 : R.eq 7 13 = false → R.eq 7 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm10015; let u2 := hm10047; hr9870 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10063 : R.eq 9 20 = false → R.eq 9 26 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9896; let u2 := hm9992; hr9872 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10065 : R.eq 7 26 = false → R.eq 7 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9909; let u2 := hm9935; hr9878 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10075 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9839; let u1 := hm9877; let u2 := hm9899; hr9898 u0 a0 a1 u2 a2 u1
  have c10078 : R.eq 5 26 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9976; let u2 := hm10050; hr9908 u2 a0 a1 u1 a2 u0
  have c10089 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9904; let u2 := hm10003; hr9929 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10106 : R.eq 13 19 = false → R.eq 13 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9935; let u2 := hm9988; hr9955 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10114 : R.eq 9 27 = false → R.eq 14 18 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9877; let u2 := hm9896; let u3 := hm9899; let u4 := hm9956; let u5 := hm9960; let u6 := hm9976; let u7 := hm10013; let u8 := hm10015; let u9 := hm10044; let u10 := hm10047; let u11 := hm10050; let u12 := of_f (fun u_h => c10075 u_h a0 a2); let u13 := R.transF2 (R.symm 9 26 u12) (R.symmF u2); let u14 := R.symm 27 13 (r4_1 hr10045 (R.symmF u4) (R.symmF a0) (R.symmF u10) (R.symmF u13) (R.symmF u8)); let u15 := R.transF1 (R.symm 13 27 u14) u5; let u16 := R.transF1 (R.symm 13 27 u14) u7; let u17 := of_f (fun u_h => c10078 u_h u16 u15); let u18 := R.transF1 (R.symm 5 26 u17) (R.symmF u0); hr9989 u3 a2 a1 u1 (R.symmF u18) (R.symmF u9)
  have c10119 : R.eq 6 20 = false → R.eq 6 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9841; let u1 := hm9896; let u2 := hm9917; hr9973 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10137 : R.eq 5 20 = false → R.eq 5 26 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9896; let u2 := hm9991; hr10002 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10143 : R.eq 5 14 = false → R.eq 5 25 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9921; let u1 := hm9988; let u2 := hm10013; hr10010 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10168 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9956; let u1 := hm10015; let u2 := hm10047; hr10045 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10170 : R.eq 8 27 = false → R.eq 12 19 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9884; let u1 := hm9935; let u2 := hm10009; hr10049 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10172 : R.eq 4 20 = false → R.eq 4 26 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9896; let u2 := hm9974; hr10052 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10176 : R.eq 0 5 = false → R.eq 0 12 = false → R.eq 5 11 = false → False := fun a0 a1 a2 => let u0 := hm9906; let u1 := hm10050; let u2 := hm10058; hr10057 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10177 : R.eq 19 26 = true → R.eq 25 27 = true → False := fun a0 a1 => let u0 := hm9877; let u1 := hm9896; let u2 := hm9911; let u3 := hm9943; let u4 := hm9948; let u5 := hm9956; let u6 := hm9960; let u7 := hm9976; let u8 := hm9991; let u9 := hm9992; let u10 := hm10013; let u11 := hm10047; let u12 := hm10050; let u13 := R.transF1 (R.symm 25 27 a1) u4; let u14 := R.transF1 (R.symm 19 26 a0) u3; let u15 := R.transF1 a0 u7; let u16 := R.transF1 a1 u5; let u17 := of_f (fun u_h => c10119 u_h u14 u16); let u18 := of_f (fun u_h => c10170 u13 u15 u_h); let u19 := R.transF1 (R.symm 12 27 u18) (R.symmF u6); let u20 := R.transF1 (R.symm 6 20 u17) (R.symmF u2); let u21 := of_f (fun u_h => c10168 u20 u_h u19); let u22 := R.transF2 (R.symm 9 27 u21) (R.symmF u0); let u23 := of_f (fun u_h => c10063 u20 u22 u_h); let u24 := R.transF1 u23 u8; let u25 := R.symm 27 5 (r4_2 hr9846 (R.symmF u5) (R.symmF u19) (R.symmF u11) (R.symmF u24) (R.symmF u10)); R.transC u25 (R.symm 12 27 u18) u12
  have c10178 : R.eq 25 27 = true → False := fun a0 => let u0 := hm9835; let u1 := hm9877; let u2 := hm9884; let u3 := hm9896; let u4 := hm9899; let u5 := hm9909; let u6 := hm9921; let u7 := hm9935; let u8 := hm9948; let u9 := hm9956; let u10 := hm9988; let u11 := hm10015; let u12 := hm10030; let u13 := hm10047; let u14 := of_t (fun u_h => c10177 u_h a0); let u15 := R.transF1 (R.symm 25 27 a0) u6; let u16 := R.transF1 (R.symm 25 27 a0) u8; let u17 := R.transF1 (R.symm 25 27 a0) u12; let u18 := R.symm 26 8 (r4_2 hr9861 u1 (R.symmF u14) (R.symmF u7) (R.symmF u16) (R.symmF u2)); let u19 := of_f (fun u_h => c10065 u_h u17 u14); let u20 := R.transF1 (R.symm 8 26 u18) (R.symmF u0); let u21 := R.transF2 (R.symm 7 26 u19) (R.symmF u3); let u22 := of_f (fun u_h => c10075 u20 u_h u15); let u23 := R.transF2 (R.symm 9 27 u22) (R.symmF u9); let u24 := R.transF1 (R.symm 9 27 u22) (R.symmF u11); let u25 := of_f (fun u_h => c10062 u_h u21 u23); let u26 := of_f (fun u_h => c10106 u_h u24 u15); R.transC u25 u26 u5
  have c10179 : R.eq 13 27 = false → R.eq 20 24 = true → False := fun a0 a1 => let u0 := hm9839; let u1 := hm9877; let u2 := hm9917; let u3 := hm9956; let u4 := hm9960; let u5 := hm9976; let u6 := hm9991; let u7 := hm9992; let u8 := hm10013; let u9 := hm10047; let u10 := hm10050; let u11 := of_t (fun u_h => c10178 u_h); let u12 := R.transF1 a1 u7; let u13 := of_f (fun u_h => c10168 u12 u_h a0); let u14 := R.transF1 a1 u6; let u15 := R.transF1 (R.symm 9 27 u13) (R.symmF u0); let u16 := R.symm 27 5 (r4_2 hr9846 (R.symmF u3) (R.symmF a0) (R.symmF u9) (R.symmF u14) (R.symmF u8)); let u17 := R.transF2 (R.symm 5 27 u16) (R.symmF u1); let u18 := R.transF2 (R.symm 5 27 u16) (R.symmF u11); let u19 := R.transF2 (R.symm 5 27 u16) (R.symmF u15); let u20 := of_f (fun u_h => c10143 u19 u18 u_h); let u21 := r4_4 hr9915 u10 u17 u18 u5 (R.symmF u2); R.transC u21 (R.symm 13 25 u20) u4
  have c10183 : R.eq 13 27 = true → False := fun a0 => let u0 := hm9865; let u1 := hm9917; let u2 := hm9960; let u3 := hm9976; let u4 := hm9988; let u5 := hm10013; let u6 := hm10015; let u7 := hm10044; let u8 := hm10050; let u9 := of_t (fun u_h => c10178 u_h); let u10 := R.transF2 (R.symm 13 27 a0) (R.symmF u9); let u11 := R.transF1 (R.symm 13 27 a0) (R.symmF u4); let u12 := R.transF1 (R.symm 13 27 a0) u6; let u13 := R.transF1 (R.symm 13 27 a0) u2; let u14 := R.transF1 (R.symm 13 27 a0) u5; let u15 := of_f (fun u_h => c10114 u12 u_h u11); let u16 := of_f (fun u_h => c10078 u_h u14 u13); let u17 := R.transF1 u15 u0; let u18 := R.transF2 (R.symm 5 26 u16) (R.symmF u1); c10143 u17 u18 u10
  have c10194 : R.eq 9 27 = false → False := fun a0 => let u0 := hm9849; let u1 := hm9855; let u2 := hm9865; let u3 := hm9869; let u4 := hm9877; let u5 := hm9896; let u6 := hm9899; let u7 := hm9925; let u8 := hm9963; let u9 := hm10003; let u10 := hm10009; let u11 := hm10044; let u12 := hm10046; let u13 := hm10047; let u14 := hm10058; let u15 := of_t (fun u_h => c10183 u_h); let u16 := of_t (fun u_h => c10179 u15 u_h); let u17 := of_f (fun u_h => c10168 u_h a0 u15); let u18 := R.transF2 (R.symm 9 20 u17) u5; let u19 := R.transF2 (R.symm 9 20 u17) (R.symmF u8); let u20 := R.symm 26 18 (r4_1 hr9840 u4 (R.symmF u18) (R.symmF u11) (R.symmF a0) (R.symmF u3)); let u21 := R.transF1 u20 u6; let u22 := R.transF1 (R.symm 18 26 u20) u0; let u23 := R.transF1 (R.symm 18 26 u20) u2; let u24 := of_f (fun u_h => c10060 u19 u_h u21); let u25 := of_f (fun u_h => c10172 u_h u22 u16); let u26 := of_f (fun u_h => c10137 u_h u23 u16); let u27 := R.transF1 u24 u2; let u28 := R.transF1 (R.symm 4 20 u25) u1; let u29 := R.transF1 u26 u28; let u30 := R.transF1 (R.symm 5 20 u26) u12; let u31 := R.transF1 u17 u28; let u32 := of_f (fun u_h => c10176 u29 u_h u27); let u33 := R.transF1 u17 u30; let u34 := of_f (fun u_h => c10089 u_h u31 u33); R.transC (R.symm 0 8 u34) u32 u10
  exact let u0 := hm9877; let u1 := hm9896; let u2 := hm9956; let u3 := hm9992; let u4 := of_t (fun u_h => c10183 u_h); let u5 := of_t (fun u_h => c10179 u4 u_h); let u6 := of_f (fun u_h => c10194 u_h); let u7 := R.transF2 (R.symm 9 27 u6) (R.symmF u0); let u8 := R.transF2 (R.symm 9 27 u6) (R.symmF u2); c10063 u8 u7 u5

theorem bad24_167 : ¬ PathGood 2 4 (codeToTourney 8 67256832) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67256832 c
  have hm9834 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9862 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm10041 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm9855 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm10021 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10073 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9897 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm9967 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9839 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9881 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9903 : R.eq 14 26 = false := hm2_of hnomono 4 5 7 rfl
  have hm9859 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9898 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9928 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9975 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9983 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9925 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9857 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9950 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9923 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm9932 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm9961 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9869 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9917 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm10069 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9978 : R.eq 17 23 = false := R.symmF (hm2_of hnomono 7 2 6 rfl)
  have hm10057 : R.eq 23 26 = false := R.symmF (hm2_of hnomono 5 7 2 rfl)
  have hm9930 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm9841 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hm9850 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9968 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm10029 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9996 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9970 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm10017 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm9888 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9908 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9914 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm10002 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10016 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm10039 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10053 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10072 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9934 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm9982 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10013 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm10085 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9867 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9890 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9973 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm10046 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm10056 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9960 : R.eq 1 23 = false := R.symmF (hm2_of hnomono 7 2 0 rfl)
  have hr9875 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 17 = false → R.eq 9 8 = false → R.eq 9 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 5 3 4 2 6 rfl
  have hr9886 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr9887 : R.eq 25 8 = false → R.eq 25 17 = false → R.eq 25 20 = false → R.eq 8 17 = false → R.eq 8 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 7 4 2 6 5 rfl
  have hr9902 : R.eq 9 14 = false → R.eq 9 26 = false → R.eq 9 27 = false → R.eq 14 26 = false → R.eq 14 27 = false → R.eq 26 27 = false → False := hr4_of hnorain 3 4 5 7 6 rfl
  have hr9916 : R.eq 17 20 = false → R.eq 17 26 = false → R.eq 17 24 = false → R.eq 20 26 = false → R.eq 20 24 = false → R.eq 26 24 = false → False := hr4_of hnorain 2 6 5 7 3 rfl
  have hr9947 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 2 = false → R.eq 20 12 = false → R.eq 20 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 7 6 5 2 1 rfl
  have hr9951 : R.eq 26 25 = false → R.eq 26 8 = false → R.eq 26 17 = false → R.eq 25 8 = false → R.eq 25 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 5 7 4 2 6 rfl
  have hr9956 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 12 = false → R.eq 19 14 = false → R.eq 19 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 7 6 4 5 2 rfl
  have hr10040 : R.eq 8 17 = false → R.eq 8 20 = false → R.eq 8 26 = false → R.eq 17 20 = false → R.eq 17 26 = false → R.eq 20 26 = false → False := hr4_of hnorain 4 2 6 5 7 rfl
  have hr9965 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 6 = false → R.eq 17 19 = false → R.eq 17 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 5 2 6 4 0 rfl
  have hr9977 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 6 = false → R.eq 18 9 = false → R.eq 18 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 7 6 3 4 0 rfl
  have hr9900 : R.eq 26 23 = false → R.eq 26 17 = false → R.eq 26 19 = false → R.eq 23 17 = false → R.eq 23 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 5 7 2 6 4 rfl
  have hr10060 : R.eq 14 26 = false → R.eq 14 23 = false → R.eq 14 17 = false → R.eq 26 23 = false → R.eq 26 17 = false → R.eq 23 17 = false → False := hr4_of hnorain 4 5 7 2 6 rfl
  have hr9988 : R.eq 25 14 = false → R.eq 25 12 = false → R.eq 25 17 = false → R.eq 14 12 = false → R.eq 14 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 7 4 5 2 6 rfl
  have hr9994 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 6 5 3 1 rfl
  have hr9995 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 6 = false → R.eq 26 25 = false → R.eq 26 6 = false → R.eq 25 6 = false → False := hr4_of hnorain 6 5 7 4 0 rfl
  have hr9997 : R.eq 26 27 = false → R.eq 26 18 = false → R.eq 26 4 = false → R.eq 27 18 = false → R.eq 27 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 7 6 3 1 rfl
  have hr9999 : R.eq 26 23 = false → R.eq 26 2 = false → R.eq 26 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 7 2 1 0 rfl
  have hr10009 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr10024 : R.eq 23 17 = false → R.eq 23 19 = false → R.eq 23 14 = false → R.eq 17 19 = false → R.eq 17 14 = false → R.eq 19 14 = false → False := hr4_of hnorain 7 2 6 4 5 rfl
  have hr10061 : R.eq 19 14 = false → R.eq 19 12 = false → R.eq 19 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 4 5 2 1 rfl
  have hr10077 : R.eq 20 26 = false → R.eq 20 24 = false → R.eq 20 4 = false → R.eq 26 24 = false → R.eq 26 4 = false → R.eq 24 4 = false → False := hr4_of hnorain 6 5 7 3 1 rfl
  have hr10078 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 7 6 5 2 0 rfl
  have hr10082 : R.eq 14 26 = false → R.eq 14 23 = false → R.eq 14 2 = false → R.eq 26 23 = false → R.eq 26 2 = false → R.eq 23 2 = false → False := hr4_of hnorain 4 5 7 2 1 rfl
  have hr10086 : R.eq 25 14 = false → R.eq 25 12 = false → R.eq 25 1 = false → R.eq 14 12 = false → R.eq 14 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 7 4 5 2 0 rfl
  have hr9837 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 26 25 = false → R.eq 26 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 6 5 7 4 1 rfl
  have hr9876 : R.eq 23 17 = false → R.eq 23 19 = false → R.eq 23 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 7 2 6 4 1 rfl
  have hr9849 : R.eq 24 5 = false → R.eq 24 2 = false → R.eq 24 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 3 2 1 0 rfl
  have hr9863 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 8 = false → R.eq 27 19 = false → R.eq 27 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 7 6 4 2 rfl
  have hr9868 : R.eq 17 20 = false → R.eq 17 13 = false → R.eq 17 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 2 6 5 3 4 rfl
  have hr9832 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9838 : R.eq 26 27 = false → R.eq 26 18 = false → R.eq 26 5 = false → R.eq 27 18 = false → R.eq 27 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 7 6 3 2 rfl
  have c10094 : R.eq 8 13 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9862; let u2 := hm10041; hr9875 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c10099 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm10021; let u2 := hm10073; hr9886 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10100 : R.eq 8 20 = false → R.eq 17 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9897; let u2 := hm9967; hr9887 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c10105 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9839; let u1 := hm9881; let u2 := hm9903; hr9902 u0 a0 a1 u2 a2 u1
  have c10113 : R.eq 17 24 = false → R.eq 17 26 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9897; let u2 := hm9898; hr9916 u1 a1 a0 u2 a2 (R.symmF u0)
  have c10135 : R.eq 2 20 = false → R.eq 2 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9928; let u1 := hm9975; let u2 := hm9983; hr9947 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10138 : R.eq 8 26 = false → R.eq 17 25 = false → R.eq 17 26 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9925; let u2 := hm9967; hr9951 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10141 : R.eq 12 19 = false → R.eq 12 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9857; let u2 := hm9950; hr9956 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10146 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9897; let u2 := hm9898; let u3 := hm9925; let u4 := hm9967; let u5 := of_f (fun u_h => c10100 a0 u_h a2); let u6 := R.transF2 (R.symm 17 25 u5) u3; hr10040 u0 a0 a1 u1 u6 u2
  have c10148 : R.eq 6 12 = false → R.eq 6 17 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm9923; let u1 := hm9932; let u2 := hm9961; hr9965 u1 a2 (R.symmF a0) u0 (R.symmF a1) (R.symmF u2)
  have c10153 : R.eq 6 18 = false → R.eq 6 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9869; let u1 := hm9917; let u2 := hm10069; hr9977 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10155 : R.eq 14 17 = false → R.eq 17 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9903; let u2 := hm9923; let u3 := hm9978; let u4 := hm10057; let u5 := R.symm 23 19 (r4_4 hr9900 (R.symmF u4) (R.symmF a1) (R.symmF a2) (R.symmF u3) u2); let u6 := R.transF1 (R.symm 19 23 u5) u0; hr10060 u1 u6 a0 (R.symmF u4) (R.symmF a1) (R.symmF u3)
  have c10160 : R.eq 12 25 = false → R.eq 14 17 = false → R.eq 17 25 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9930; let u2 := hm9932; hr9988 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c10166 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9975; let u1 := hm10021; let u2 := hm10073; hr9994 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10167 : R.eq 6 20 = false → R.eq 6 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9841; let u1 := hm9898; let u2 := hm9925; hr9995 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10168 : R.eq 4 26 = false → R.eq 4 27 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9881; let u2 := hm10069; hr9997 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10170 : R.eq 0 23 = false → R.eq 0 26 = false → R.eq 2 26 = false → False := fun a0 a1 a2 => let u0 := hm9968; let u1 := hm10029; let u2 := hm10057; hr9999 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10177 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9928; let u1 := hm9983; let u2 := hm10029; hr10009 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10186 : R.eq 14 17 = false → R.eq 14 23 = false → R.eq 19 23 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9923; let u2 := hm9978; hr10024 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10199 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 17 26 = false → False := fun a0 a1 a2 => let u0 := hm9897; let u1 := hm9967; let u2 := of_f (fun u_h => c10138 a1 u_h a2); let u3 := R.transF1 (R.symm 17 25 u2) (R.symmF u0); c10146 a0 a1 u3
  have c10214 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9857; let u2 := hm9983; hr10061 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10226 : R.eq 4 20 = false → R.eq 4 26 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9898; let u2 := hm9996; hr10077 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10227 : R.eq 1 20 = false → R.eq 1 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9928; let u1 := hm9970; let u2 := hm9975; hr10078 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10230 : R.eq 2 14 = false → R.eq 2 26 = false → R.eq 14 23 = false → False := fun a0 a1 a2 => let u0 := hm9903; let u1 := hm9968; let u2 := hm10057; hr10082 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10233 : R.eq 1 14 = false → R.eq 1 25 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9930; let u2 := hm9970; hr10086 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10234 : R.eq 24 27 = true → R.eq 6 26 = false → R.eq 6 27 = false → R.eq 4 26 = false → False := fun a0 a1 a2 a3 => let u0 := hm9996; let u1 := hm10017; let u2 := hm10069; let u3 := R.transF1 (R.symm 24 27 a0) u0; let u4 := R.transF1 (R.symm 24 27 a0) u1; let u5 := of_f (fun u_h => c10168 a3 u3 u_h); let u6 := of_f (fun u_h => c10153 u_h a2 u4); R.transC u6 u5 a1
  have c10235 : R.eq 19 26 = true → R.eq 25 27 = true → False := fun a0 a1 => let u0 := hm9841; let u1 := hm9855; let u2 := hm9859; let u3 := hm9888; let u4 := hm9898; let u5 := hm9908; let u6 := hm9914; let u7 := hm9923; let u8 := hm9925; let u9 := hm9928; let u10 := hm9950; let u11 := hm9961; let u12 := hm9967; let u13 := hm9975; let u14 := hm9978; let u15 := hm9983; let u16 := hm9996; let u17 := hm10002; let u18 := hm10016; let u19 := hm10021; let u20 := hm10029; let u21 := hm10039; let u22 := hm10053; let u23 := hm10057; let u24 := hm10072; let u25 := hm10073; let u26 := R.transF1 (R.symm 19 26 a0) u11; let u27 := R.transF2 (R.symm 19 26 a0) (R.symmF u23); let u28 := R.transF1 (R.symm 19 26 a0) u7; let u29 := R.transF1 (R.symm 19 26 a0) u3; let u30 := R.transF1 a1 u13; let u31 := of_f (fun u_h => c10167 u_h u26 u30); let u32 := of_f (fun u_h => c10138 u29 u_h u28); let u33 := of_f (fun u_h => c10199 u_h u29 u28); let u34 := R.transF2 (R.symm 6 20 u31) (R.symmF u9); let u35 := R.transF1 u32 u0; let u36 := of_f (fun u_h => c10148 u34 u35 u_h); let u37 := R.transF2 (R.symm 12 19 u36) u10; let u38 := R.transF2 (R.symm 19 26 a0) (R.symmF u2); let u39 := R.transF1 (R.symm 19 26 a0) u6; let u40 := R.transF1 (R.symm 25 27 a1) u0; let u41 := R.trans 17 25 27 u32 a1; let u42 := R.transF1 u32 u22; let u43 := R.transF1 (R.symm 8 20 u33) u5; let u44 := R.trans 12 19 26 u36 a0; let u45 := R.transF1 (R.symm 12 26 u44) u15; let u46 := R.transF2 (R.symm 12 19 u36) u38; let u47 := R.symm 20 7 (r4_2 hr9837 u4 u30 (R.symmF u8) (R.symmF u39) (R.symmF u22)); let u48 := R.symm 23 7 (r4_2 hr9876 (R.symmF u14) (R.symmF u27) u7 (R.symmF u42) (R.symmF u6)); let u49 := of_f (fun u_h => c10135 u43 u_h u37); let u50 := R.transF1 (R.symm 7 20 u47) u17; let u51 := R.transF1 (R.symm 7 23 u48) u17; let u52 := of_f (fun u_h => c10177 u_h u50 u43); let u53 := of_f (fun u_h => c10170 u51 u_h u45); let u54 := R.transF2 (R.symm 0 12 u52) u46; let u55 := R.transF1 (R.symm 0 26 u53) (R.symmF u1); let u56 := of_t (fun u_h => c10234 u_h u26 u40 u55); let u57 := R.transF2 (R.symm 17 27 u41) (R.symmF u56); let u58 := R.transF2 (R.symm 2 27 u49) (R.symmF u56); let u59 := of_f (fun u_h => c10113 u57 u28 u_h); let u60 := R.symm 5 0 (r4_4 hr9849 (R.symmF u18) (R.symmF u58) (R.symmF u54) (R.symmF u24) (R.symmF u20)); let u61 := R.transF1 u59 u16; let u62 := R.transF2 (R.symm 0 5 u60) u21; c10099 u62 u50 u61
  have c10236 : R.eq 25 27 = true → False := fun a0 => let u0 := hm9881; let u1 := hm9888; let u2 := hm9897; let u3 := hm9898; let u4 := hm9925; let u5 := hm9930; let u6 := hm9950; let u7 := hm9967; let u8 := hm9975; let u9 := of_t (fun u_h => c10235 u_h a0); let u10 := R.transF1 a0 u8; let u11 := R.transF1 (R.symm 25 27 a0) u7; let u12 := R.symm 26 8 (r4_2 hr9863 u0 (R.symmF u9) (R.symmF u6) (R.symmF u11) (R.symmF u1)); let u13 := R.transF2 (R.symm 8 26 u12) (R.symmF u3); let u14 := of_f (fun u_h => c10100 u13 u_h u10); let u15 := R.transF2 (R.symm 17 25 u14) u4; let u16 := R.transF1 u14 u5; c10155 u16 u15 u9
  have c10237 : R.eq 12 26 = true → R.eq 24 27 = false → R.eq 19 26 = false → False := fun a0 _ a2 => let u0 := hm9830; let u1 := hm9839; let u2 := hm9855; let u3 := hm9881; let u4 := hm9897; let u5 := hm9923; let u6 := hm9930; let u7 := hm9932; let u8 := hm9934; let u9 := hm9967; let u10 := hm9975; let u11 := hm9978; let u12 := hm9982; let u13 := hm9983; let u14 := hm10013; let u15 := hm10017; let u16 := hm10021; let u17 := hm10029; let u18 := hm10041; let u19 := hm10057; let u20 := hm10073; let u21 := hm10085; let u22 := R.transF2 (R.symm 12 26 a0) u3; let u23 := R.transF2 (R.symm 12 26 a0) (R.symmF a2); let u24 := of_f (fun u_h => c10141 u23 u22 u_h); let u25 := R.transF1 (R.symm 14 27 u24) u8; let u26 := R.transF1 (R.symm 12 26 a0) u13; let u27 := R.transF1 (R.symm 12 26 a0) (R.symmF u7); let u28 := R.symm 23 19 (r4_4 hr9900 (R.symmF u19) (R.symmF u27) (R.symmF a2) (R.symmF u11) u5); let u29 := of_f (fun u_h => c10155 u_h u27 a2); let u30 := R.transF1 (R.symm 19 23 u28) u0; let u31 := R.transF2 u29 u6; let u32 := R.transF1 (R.symm 14 17 u29) u14; let u33 := R.transF1 (R.symm 14 17 u29) u1; let u34 := of_f (fun u_h => c10230 u_h u26 u30); let u35 := of_f (fun u_h => c10138 u_h u31 u27); let u36 := R.symm 20 9 (r4_4 hr9868 u4 (R.symmF u32) (R.symmF u33) (R.symmF u20) (R.symmF u18)); let u37 := of_f (fun u_h => c10094 u_h u33 u32); let u38 := R.transF1 (R.symm 2 14 u34) u17; let u39 := R.transF2 u36 u15; let u40 := R.trans 13 8 26 (R.symm 8 13 u37) u35; let u41 := R.transF1 (R.symm 14 27 u24) u38; let u42 := R.transF1 (R.symm 13 26 u40) u16; let u43 := R.symm 20 0 (r4_4 hr9832 (R.symmF u10) (R.symmF u25) (R.symmF u41) (R.symmF u12) (R.symmF u21)); let u44 := of_f (fun u_h => c10226 u_h u42 u39); R.transC u43 (R.symm 4 20 u44) u2
  have c10238 : R.eq 17 26 = false → R.eq 12 26 = false → R.eq 19 26 = false → False := fun a0 _ a2 => let u0 := hm9830; let u1 := hm9834; let u2 := hm9839; let u3 := hm9855; let u4 := hm9897; let u5 := hm9903; let u6 := hm9908; let u7 := hm9923; let u8 := hm9930; let u9 := hm9934; let u10 := hm9967; let u11 := hm9975; let u12 := hm9978; let u13 := hm9982; let u14 := hm10013; let u15 := hm10017; let u16 := hm10021; let u17 := hm10029; let u18 := hm10041; let u19 := hm10057; let u20 := hm10073; let u21 := hm10085; let u22 := R.symm 23 19 (r4_4 hr9900 (R.symmF u19) (R.symmF a0) (R.symmF a2) (R.symmF u12) u7); let u23 := of_f (fun u_h => c10155 u_h a0 a2); let u24 := R.transF2 u23 u8; let u25 := R.transF1 (R.symm 14 17 u23) u14; let u26 := R.transF1 (R.symm 14 17 u23) u2; let u27 := of_f (fun u_h => c10138 u_h u24 a0); let u28 := of_f (fun u_h => c10094 u_h u26 u25); let u29 := R.transF1 (R.symm 19 23 u22) u0; let u30 := R.symm 20 9 (r4_4 hr9868 u4 (R.symmF u25) (R.symmF u26) (R.symmF u20) (R.symmF u18)); let u31 := R.transF1 (R.symm 8 26 u27) u6; let u32 := R.transF1 (R.symm 8 26 u27) (R.symmF u1); let u33 := R.trans 13 8 26 (R.symm 8 13 u28) u27; let u34 := R.transF2 (R.symm 9 20 u30) u11; let u35 := R.transF2 u30 u15; let u36 := of_f (fun u_h => c10230 u_h u31 u29); let u37 := R.transF1 (R.symm 2 14 u36) u17; let u38 := of_f (fun u_h => c10105 u32 u34 u_h); let u39 := R.transF1 (R.symm 14 27 u38) u9; let u40 := R.transF1 (R.symm 14 27 u38) u37; let u41 := R.symm 20 0 (r4_4 hr9832 (R.symmF u11) (R.symmF u39) (R.symmF u40) (R.symmF u13) (R.symmF u21)); let u42 := R.transF1 (R.symm 0 20 u41) (R.symmF u3); let u43 := R.transF1 (R.symm 13 26 u33) u16; c10226 u42 u43 u35
  have c10239 : R.eq 17 26 = true → R.eq 19 26 = false → False := fun a0 _ => let u0 := hm9867; let u1 := hm9881; let u2 := hm9890; let u3 := hm9897; let u4 := hm9903; let u5 := hm9925; let u6 := hm9928; let u7 := hm9967; let u8 := hm9973; let u9 := hm10046; let u10 := hm10056; let u11 := hm10069; let u12 := of_t (fun u_h => c10236 u_h); let u13 := R.transF2 (R.symm 17 26 a0) (R.symmF u5); let u14 := R.transF1 a0 u4; let u15 := R.transF1 (R.symm 17 26 a0) (R.symmF u9); let u16 := R.transF1 (R.symm 17 26 a0) u8; let u17 := of_f (fun u_h => c10160 u_h u14 u13); let u18 := R.symm 27 5 (r4_4 hr9838 u1 (R.symmF u15) (R.symmF u16) (R.symmF u11) (R.symmF u0)); let u19 := R.transF2 (R.symm 12 25 u17) u12; let u20 := R.transF1 (R.symm 12 25 u17) (R.symmF u6); let u21 := R.transF1 (R.symm 5 27 u18) u10; let u22 := of_f (fun u_h => c10227 u_h u21 u19); let u23 := R.transF1 (R.symm 1 20 u22) (R.symmF u2); c10100 u23 u13 u20
  have c10240 : R.eq 17 26 = false → R.eq 19 26 = false → False := fun a0 a1 => let u0 := hm9839; let u1 := hm9855; let u2 := hm9881; let u3 := hm9923; let u4 := hm9930; let u5 := hm9934; let u6 := hm9967; let u7 := hm9968; let u8 := hm9975; let u9 := hm9978; let u10 := hm9982; let u11 := hm9996; let u12 := hm10013; let u13 := hm10021; let u14 := hm10029; let u15 := hm10041; let u16 := hm10057; let u17 := hm10073; let u18 := hm10085; let u19 := R.symm 23 19 (r4_4 hr9900 (R.symmF u16) (R.symmF a0) (R.symmF a1) (R.symmF u9) u3); let u20 := of_f (fun u_h => c10155 u_h a0 a1); let u21 := of_f (fun u_h => c10238 a0 u_h a1); let u22 := R.transF1 u19 u7; let u23 := R.transF2 u20 u4; let u24 := R.transF1 (R.symm 14 17 u20) u12; let u25 := R.transF1 (R.symm 14 17 u20) u0; let u26 := of_f (fun u_h => c10237 u21 u_h a1); let u27 := R.transF2 (R.symm 12 26 u21) u2; let u28 := R.transF2 (R.symm 12 26 u21) (R.symmF a1); let u29 := of_f (fun u_h => c10138 u_h u23 a0); let u30 := of_f (fun u_h => c10094 u_h u25 u24); let u31 := R.transF1 (R.symm 24 27 u26) u11; let u32 := of_f (fun u_h => c10141 u28 u27 u_h); let u33 := of_f (fun u_h => c10214 u_h u22 u28); let u34 := R.transF2 (R.symm 8 26 u29) u2; let u35 := R.transF2 u30 u34; let u36 := of_f (fun u_h => c10166 u_h u31 u35); let u37 := R.transF1 (R.symm 14 27 u32) u5; let u38 := R.transF1 (R.symm 2 14 u33) u14; let u39 := R.transF1 (R.symm 4 20 u36) u1; let u40 := R.symm 27 0 (r4_2 hr9832 (R.symmF u8) (R.symmF u37) (R.symmF u10) (R.symmF u39) (R.symmF u18)); R.transC u40 (R.symm 14 27 u32) u38
  have c10241 : R.eq 19 26 = false → False := fun a0 => let u0 := of_t (fun u_h => c10239 u_h a0); c10240 u0 a0
  exact let u0 := hm9841; let u1 := hm9888; let u2 := hm9890; let u3 := hm9897; let u4 := hm9923; let u5 := hm9928; let u6 := hm9930; let u7 := hm9932; let u8 := hm9950; let u9 := hm9960; let u10 := hm9961; let u11 := hm9967; let u12 := hm10057; let u13 := of_t (fun u_h => c10236 u_h); let u14 := of_f (fun u_h => c10241 u_h); let u15 := R.transF1 (R.symm 19 26 u14) u10; let u16 := R.transF2 (R.symm 19 26 u14) (R.symmF u12); let u17 := R.transF1 (R.symm 19 26 u14) u4; let u18 := R.transF1 (R.symm 19 26 u14) u1; let u19 := of_f (fun u_h => c10138 u18 u_h u17); let u20 := of_f (fun u_h => c10199 u_h u18 u17); let u21 := R.transF1 (R.symm 17 25 u19) (R.symmF u3); let u22 := R.transF1 u19 u0; let u23 := R.transF1 u19 u6; let u24 := R.transF1 (R.symm 17 25 u19) u7; let u25 := R.transF1 (R.symm 8 20 u20) u2; let u26 := of_f (fun u_h => c10167 u_h u15 u21); let u27 := of_f (fun u_h => c10186 u23 u_h u16); let u28 := R.transF2 (R.symm 6 20 u26) (R.symmF u5); let u29 := R.transF1 u27 u9; let u30 := of_f (fun u_h => c10148 u28 u22 u_h); let u31 := of_f (fun u_h => c10233 u29 u_h u24); let u32 := R.transF2 (R.symm 12 19 u30) u8; let u33 := R.transF2 (R.symm 1 25 u31) u13; c10227 u25 u33 u32

theorem bad24_168 : ¬ PathGood 2 4 (codeToTourney 8 67387392) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67387392 c
  have hm9832 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm9880 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9895 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9863 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9915 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9959 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9829 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9853 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm9872 : R.eq 18 24 = false := R.symmF (hm2_of hnomono 7 3 6 rfl)
  have hm9882 : R.eq 14 26 = false := hm2_of hnomono 4 5 7 rfl
  have hm9936 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9900 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm9975 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9990 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm9859 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm9898 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9992 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9875 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9985 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10017 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm10019 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9951 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9851 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9977 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm9847 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9870 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9885 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9888 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9965 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9968 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9980 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10007 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9948 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9850 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9904 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm9914 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9954 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10018 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm10029 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hr9873 : R.eq 18 20 = false → R.eq 18 26 = false → R.eq 18 25 = false → R.eq 20 26 = false → R.eq 20 25 = false → R.eq 26 25 = false → False := hr4_of hnorain 3 6 5 7 4 rfl
  have hr9874 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 9 = false → R.eq 27 19 = false → R.eq 27 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 7 6 4 3 rfl
  have hr9886 : R.eq 24 18 = false → R.eq 24 19 = false → R.eq 24 14 = false → R.eq 18 19 = false → R.eq 18 14 = false → R.eq 19 14 = false → False := hr4_of hnorain 7 3 6 4 5 rfl
  have hr9920 : R.eq 18 19 = false → R.eq 18 14 = false → R.eq 18 26 = false → R.eq 19 14 = false → R.eq 19 26 = false → R.eq 14 26 = false → False := hr4_of hnorain 3 6 4 5 7 rfl
  have hr9928 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 8 = false → R.eq 26 25 = false → R.eq 26 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 6 5 7 4 2 rfl
  have hr9931 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 18 = false → R.eq 14 13 = false → R.eq 14 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 7 4 5 3 6 rfl
  have hr9958 : R.eq 9 18 = false → R.eq 9 20 = false → R.eq 9 12 = false → R.eq 18 20 = false → R.eq 18 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 4 3 6 5 2 rfl
  have hr9983 : R.eq 9 18 = false → R.eq 9 20 = false → R.eq 9 26 = false → R.eq 18 20 = false → R.eq 18 26 = false → R.eq 20 26 = false → False := hr4_of hnorain 4 3 6 5 7 rfl
  have hr9989 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 4 5 3 2 rfl
  have hr9991 : R.eq 9 5 = false → R.eq 9 2 = false → R.eq 9 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 3 2 1 0 rfl
  have hr10000 : R.eq 25 9 = false → R.eq 25 18 = false → R.eq 25 20 = false → R.eq 9 18 = false → R.eq 9 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 7 4 3 6 5 rfl
  have hr10016 : R.eq 9 18 = false → R.eq 9 20 = false → R.eq 9 11 = false → R.eq 18 20 = false → R.eq 18 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 4 3 6 5 1 rfl
  have hr10027 : R.eq 14 26 = false → R.eq 14 24 = false → R.eq 14 5 = false → R.eq 26 24 = false → R.eq 26 5 = false → R.eq 24 5 = false → False := hr4_of hnorain 4 5 7 3 2 rfl
  have hr9836 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 26 25 = false → R.eq 26 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 6 5 7 4 1 rfl
  have hr9879 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 4 5 3 1 rfl
  have hr9835 : R.eq 14 26 = false → R.eq 14 24 = false → R.eq 14 4 = false → R.eq 26 24 = false → R.eq 26 4 = false → R.eq 24 4 = false → False := hr4_of hnorain 4 5 7 3 1 rfl
  have c10041 : R.eq 18 25 = false → R.eq 18 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9880; let u2 := hm9895; hr9873 u0 a1 a0 u1 a2 (R.symmF u2)
  have c10042 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9915; let u2 := hm9959; hr9874 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10044 : R.eq 14 18 = false → R.eq 14 24 = false → R.eq 19 24 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9853; let u2 := hm9872; hr9886 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10068 : R.eq 14 18 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9853; let u2 := hm9882; hr9920 u1 (R.symmF a0) a1 (R.symmF u0) a2 u2
  have c10074 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm9895; let u2 := hm9936; hr9928 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10077 : R.eq 13 25 = false → R.eq 14 18 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9900; let u1 := hm9975; let u2 := hm9990; hr9931 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c10092 : R.eq 9 12 = false → R.eq 12 18 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9859; let u2 := hm9898; hr9958 u1 a2 a0 u0 (R.symmF a1) (R.symmF u2)
  have c10108 : R.eq 9 20 = false → R.eq 9 26 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9859; let u2 := hm9880; hr9983 u1 a0 a1 u0 a2 u2
  have c10113 : R.eq 5 14 = false → R.eq 5 25 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9900; let u1 := hm9975; let u2 := hm9992; hr9989 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10114 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9875; let u1 := hm9985; let u2 := hm10017; hr9991 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10121 : R.eq 9 20 = false → R.eq 18 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9859; let u2 := hm10019; hr10000 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c10129 : R.eq 9 11 = false → R.eq 11 18 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9859; let u2 := hm9951; hr10016 u1 a2 a0 u0 (R.symmF a1) (R.symmF u2)
  have c10136 : R.eq 5 14 = false → R.eq 5 26 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9882; let u2 := hm9977; hr10027 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10141 : R.eq 19 26 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9847; let u1 := hm9851; let u2 := hm9853; let u3 := hm9870; let u4 := hm9880; let u5 := hm9885; let u6 := hm9888; let u7 := hm9895; let u8 := hm9900; let u9 := hm9936; let u10 := hm9959; let u11 := hm9965; let u12 := hm9968; let u13 := hm9975; let u14 := hm9977; let u15 := hm9980; let u16 := hm9990; let u17 := hm9992; let u18 := hm10007; let u19 := hm10017; let u20 := R.transF2 (R.symm 19 26 a0) (R.symmF u1); let u21 := R.transF1 (R.symm 19 26 a0) u2; let u22 := of_f (fun u_h => c10041 u_h u21 a1); let u23 := R.transF1 u22 u8; let u24 := R.transF1 (R.symm 19 26 a0) u10; let u25 := of_f (fun u_h => c10108 u_h u24 u21); let u26 := R.transF1 (R.symm 19 26 a0) u6; let u27 := R.transF1 (R.symm 19 26 a0) u3; let u28 := of_f (fun u_h => c10044 u23 u_h u20); let u29 := R.transF1 (R.symm 18 25 u22) u16; let u30 := R.symm 20 7 (r4_2 hr9836 u4 a1 (R.symmF u7) (R.symmF u26) (R.symmF u18)); let u31 := of_f (fun u_h => c10074 u_h u27 a1); let u32 := R.transF1 u28 u11; let u33 := R.transF1 u28 u14; let u34 := R.transF1 (R.symm 7 20 u30) u12; let u35 := R.transF1 (R.symm 8 20 u31) u5; let u36 := R.symm 25 4 (r4_2 hr9879 (R.symmF u8) (R.symmF u29) (R.symmF u13) (R.symmF u32) (R.symmF u15)); let u37 := of_f (fun u_h => c10113 u33 u_h u29); let u38 := R.transF1 u25 u34; let u39 := R.transF1 u25 u35; let u40 := of_f (fun u_h => c10114 u_h u38 u39); let u41 := R.transF1 (R.symm 4 25 u36) u0; R.transC u40 u37 u41
  have c10143 : R.eq 18 26 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9880; let u1 := hm9895; let u2 := hm9900; let u3 := of_t (fun u_h => c10141 u_h a1); let u4 := of_f (fun u_h => c10068 u_h a0 u3); let u5 := of_f (fun u_h => c10041 u_h a0 a1); R.transC u4 u5 u2
  have c10144 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9859; let u1 := hm9895; let u2 := hm9915; let u3 := hm9948; let u4 := hm9959; let u5 := hm10019; let u6 := of_t (fun u_h => c10141 u_h a0); let u7 := of_f (fun u_h => c10143 u_h a0); let u8 := R.transF2 (R.symm 18 26 u7) (R.symmF u1); let u9 := R.transF1 (R.symm 18 26 u7) u0; let u10 := of_f (fun u_h => c10121 u_h u8 a0); let u11 := of_f (fun u_h => c10042 u9 u_h u6); R.transC (R.symm 9 20 u10) u11 u3
  exact let u0 := hm9832; let u1 := hm9847; let u2 := hm9850; let u3 := hm9851; let u4 := hm9872; let u5 := hm9875; let u6 := hm9882; let u7 := hm9904; let u8 := hm9914; let u9 := hm9954; let u10 := hm9965; let u11 := hm9975; let u12 := hm9990; let u13 := hm10017; let u14 := hm10018; let u15 := hm10019; let u16 := hm10029; let u17 := of_f (fun u_h => c10144 u_h); let u18 := R.transF1 (R.symm 20 25 u17) u0; let u19 := R.transF1 (R.symm 20 25 u17) u14; let u20 := R.transF1 u17 u15; let u21 := of_f (fun u_h => c10077 u19 u_h u18); let u22 := R.transF2 u21 u6; let u23 := R.transF2 (R.symm 14 18 u21) u4; let u24 := R.transF1 (R.symm 14 18 u21) u7; let u25 := R.transF1 (R.symm 14 18 u21) u2; let u26 := of_f (fun u_h => c10108 u20 u_h u22); let u27 := of_f (fun u_h => c10129 u_h u24 u20); let u28 := of_f (fun u_h => c10092 u_h u25 u20); let u29 := R.transF1 (R.symm 9 26 u26) u8; let u30 := R.transF1 (R.symm 9 26 u26) u5; let u31 := R.transF1 u27 u16; let u32 := R.transF1 u28 u9; let u33 := R.symm 14 4 (r4_2 hr9835 u6 u23 (R.symmF u3) (R.symmF u29) (R.symmF u10)); let u34 := of_f (fun u_h => c10136 u_h u30 u23); let u35 := of_f (fun u_h => c10114 u_h u31 u32); let u36 := R.transF1 (R.symm 4 14 u33) u1; R.transC u35 u34 u36

theorem bad24_169 : ¬ PathGood 2 4 (codeToTourney 8 67387424) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67387424 c
  have hm9832 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm9888 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9907 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9865 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9925 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9982 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9829 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9853 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm9875 : R.eq 18 24 = false := R.symmF (hm2_of hnomono 7 3 6 rfl)
  have hm9891 : R.eq 14 26 = false := hm2_of hnomono 4 5 7 rfl
  have hm9948 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9911 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm10000 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm10012 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm9850 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm10045 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9859 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm9910 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9949 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm10006 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10030 : R.eq 23 26 = false := R.symmF (hm2_of hnomono 5 7 2 rfl)
  have hm9974 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10044 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9890 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm10029 : R.eq 5 23 = false := R.symmF (hm2_of hnomono 7 2 3 rfl)
  have hm9984 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9971 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9847 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9851 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9857 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm9873 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9894 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9899 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9988 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9993 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10004 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10028 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9965 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9914 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm9924 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm10037 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm10043 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hr9876 : R.eq 18 20 = false → R.eq 18 26 = false → R.eq 18 25 = false → R.eq 20 26 = false → R.eq 20 25 = false → R.eq 26 25 = false → False := hr4_of hnorain 3 6 5 7 4 rfl
  have hr9878 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 9 = false → R.eq 27 19 = false → R.eq 27 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 7 6 4 3 rfl
  have hr9896 : R.eq 24 18 = false → R.eq 24 19 = false → R.eq 24 14 = false → R.eq 18 19 = false → R.eq 18 14 = false → R.eq 19 14 = false → False := hr4_of hnorain 7 3 6 4 5 rfl
  have hr9930 : R.eq 18 19 = false → R.eq 18 14 = false → R.eq 18 26 = false → R.eq 19 14 = false → R.eq 19 26 = false → R.eq 14 26 = false → False := hr4_of hnorain 3 6 4 5 7 rfl
  have hr9939 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 8 = false → R.eq 26 25 = false → R.eq 26 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 6 5 7 4 2 rfl
  have hr9943 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 18 = false → R.eq 14 13 = false → R.eq 14 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 7 4 5 3 6 rfl
  have hr9979 : R.eq 25 14 = false → R.eq 25 12 = false → R.eq 25 5 = false → R.eq 14 12 = false → R.eq 14 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 4 5 2 3 rfl
  have hr9981 : R.eq 9 18 = false → R.eq 9 20 = false → R.eq 9 12 = false → R.eq 18 20 = false → R.eq 18 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 4 3 6 5 2 rfl
  have hr9992 : R.eq 26 23 = false → R.eq 26 2 = false → R.eq 26 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 7 2 1 0 rfl
  have hr9998 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr10005 : R.eq 9 18 = false → R.eq 9 20 = false → R.eq 9 26 = false → R.eq 18 20 = false → R.eq 18 26 = false → R.eq 20 26 = false → False := hr4_of hnorain 4 3 6 5 7 rfl
  have hr10020 : R.eq 25 9 = false → R.eq 25 18 = false → R.eq 25 20 = false → R.eq 9 18 = false → R.eq 9 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 7 4 3 6 5 rfl
  have hr10035 : R.eq 26 23 = false → R.eq 26 5 = false → R.eq 26 4 = false → R.eq 23 5 = false → R.eq 23 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 5 7 2 3 1 rfl
  have hr10040 : R.eq 26 25 = false → R.eq 26 8 = false → R.eq 26 5 = false → R.eq 25 8 = false → R.eq 25 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 5 7 4 2 3 rfl
  have hr10042 : R.eq 9 18 = false → R.eq 9 20 = false → R.eq 9 11 = false → R.eq 18 20 = false → R.eq 18 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 4 3 6 5 1 rfl
  have hr9837 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 26 25 = false → R.eq 26 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 6 5 7 4 1 rfl
  have hr9886 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 4 5 3 1 rfl
  have c10070 : R.eq 18 25 = false → R.eq 18 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9888; let u2 := hm9907; hr9876 u0 a1 a0 u1 a2 (R.symmF u2)
  have c10072 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9925; let u2 := hm9982; hr9878 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10077 : R.eq 14 18 = false → R.eq 14 24 = false → R.eq 19 24 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9853; let u2 := hm9875; hr9896 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10102 : R.eq 14 18 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9853; let u2 := hm9891; hr9930 u1 (R.symmF a0) a1 (R.symmF u0) a2 u2
  have c10109 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9888; let u1 := hm9907; let u2 := hm9948; hr9939 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10113 : R.eq 13 25 = false → R.eq 14 18 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm10000; let u2 := hm10012; hr9943 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c10136 : R.eq 5 14 = false → R.eq 5 25 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9911; let u2 := hm10045; hr9979 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10138 : R.eq 9 12 = false → R.eq 12 18 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9859; let u2 := hm9910; hr9981 u1 a2 a0 u0 (R.symmF a1) (R.symmF u2)
  have c10146 : R.eq 0 23 = false → R.eq 0 26 = false → R.eq 2 26 = false → False := fun a0 a1 a2 => let u0 := hm9949; let u1 := hm10006; let u2 := hm10030; hr9992 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10150 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9910; let u1 := hm9974; let u2 := hm10006; hr9998 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10154 : R.eq 9 20 = false → R.eq 9 26 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9859; let u2 := hm9888; hr10005 u1 a0 a1 u0 a2 u2
  have c10166 : R.eq 9 20 = false → R.eq 18 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9859; let u2 := hm10044; hr10020 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c10174 : R.eq 4 23 = false → R.eq 4 26 = false → R.eq 5 26 = false → False := fun a0 a1 a2 => let u0 := hm9890; let u1 := hm10029; let u2 := hm10030; hr10035 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10177 : R.eq 5 25 = false → R.eq 5 26 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm9907; let u1 := hm9948; let u2 := hm9984; hr10040 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10179 : R.eq 9 11 = false → R.eq 11 18 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9859; let u2 := hm9971; hr10042 u1 a2 a0 u0 (R.symmF a1) (R.symmF u2)
  have c10192 : R.eq 19 26 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9847; let u1 := hm9851; let u2 := hm9853; let u3 := hm9857; let u4 := hm9873; let u5 := hm9888; let u6 := hm9891; let u7 := hm9894; let u8 := hm9899; let u9 := hm9907; let u10 := hm9911; let u11 := hm9948; let u12 := hm9988; let u13 := hm9993; let u14 := hm10000; let u15 := hm10004; let u16 := hm10006; let u17 := hm10012; let u18 := hm10028; let u19 := hm10045; let u20 := R.transF2 (R.symm 19 26 a0) (R.symmF u1); let u21 := R.transF1 (R.symm 19 26 a0) u2; let u22 := of_f (fun u_h => c10070 u_h u21 a1); let u23 := R.transF1 u22 u10; let u24 := R.transF1 (R.symm 19 26 a0) u8; let u25 := R.transF1 (R.symm 19 26 a0) u4; let u26 := of_f (fun u_h => c10077 u23 u_h u20); let u27 := R.transF1 (R.symm 18 25 u22) u17; let u28 := R.transF1 (R.symm 18 25 u22) u3; let u29 := R.symm 20 7 (r4_2 hr9837 u5 a1 (R.symmF u9) (R.symmF u24) (R.symmF u18)); let u30 := of_f (fun u_h => c10109 u_h u25 a1); let u31 := R.transF1 u26 u12; let u32 := of_f (fun u_h => c10177 u28 u_h u25); let u33 := R.transF1 (R.symm 7 20 u29) u13; let u34 := R.transF1 (R.symm 8 20 u30) u7; let u35 := R.symm 25 4 (r4_2 hr9886 (R.symmF u10) (R.symmF u27) (R.symmF u14) (R.symmF u31) (R.symmF u15)); let u36 := R.transF2 (R.symm 5 26 u32) (R.symmF u6); let u37 := of_f (fun u_h => c10136 u36 u28 u_h); let u38 := of_f (fun u_h => c10150 u_h u33 u34); let u39 := R.transF1 (R.symm 4 25 u35) u0; R.transC u38 u37 u39
  have c10194 : R.eq 18 26 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9888; let u1 := hm9907; let u2 := hm9911; let u3 := of_t (fun u_h => c10192 u_h a1); let u4 := of_f (fun u_h => c10102 u_h a0 u3); let u5 := of_f (fun u_h => c10070 u_h a0 a1); R.transC u4 u5 u2
  have c10195 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9859; let u1 := hm9907; let u2 := hm9925; let u3 := hm9965; let u4 := hm9982; let u5 := hm10044; let u6 := of_t (fun u_h => c10192 u_h a0); let u7 := of_f (fun u_h => c10194 u_h a0); let u8 := R.transF2 (R.symm 18 26 u7) (R.symmF u1); let u9 := R.transF1 (R.symm 18 26 u7) u0; let u10 := of_f (fun u_h => c10166 u_h u8 a0); let u11 := of_f (fun u_h => c10072 u9 u_h u6); R.transC (R.symm 9 20 u10) u11 u3
  exact let u0 := hm9832; let u1 := hm9847; let u2 := hm9850; let u3 := hm9857; let u4 := hm9891; let u5 := hm9907; let u6 := hm9910; let u7 := hm9914; let u8 := hm9924; let u9 := hm9974; let u10 := hm10000; let u11 := hm10006; let u12 := hm10012; let u13 := hm10030; let u14 := hm10037; let u15 := hm10043; let u16 := hm10044; let u17 := hm10045; let u18 := of_f (fun u_h => c10195 u_h); let u19 := R.transF1 (R.symm 20 25 u18) u0; let u20 := R.transF1 (R.symm 20 25 u18) u15; let u21 := R.transF1 u18 u16; let u22 := R.transF1 (R.symm 20 25 u18) u6; let u23 := of_f (fun u_h => c10113 u20 u_h u19); let u24 := R.transF2 u23 u4; let u25 := R.transF1 (R.symm 14 18 u23) u7; let u26 := R.transF1 (R.symm 14 18 u23) u2; let u27 := R.transF1 u23 u3; let u28 := of_f (fun u_h => c10154 u21 u_h u24); let u29 := of_f (fun u_h => c10179 u_h u25 u21); let u30 := of_f (fun u_h => c10138 u_h u26 u21); let u31 := of_f (fun u_h => c10136 u27 u_h u22); let u32 := R.transF1 (R.symm 9 26 u28) u8; let u33 := R.transF1 u29 u14; let u34 := R.trans 12 9 26 (R.symm 9 12 u30) u28; let u35 := R.transF2 (R.symm 5 25 u31) u5; let u36 := of_f (fun u_h => c10174 u_h u32 u35); let u37 := R.transF1 (R.symm 9 26 u28) u33; let u38 := R.transF1 (R.symm 12 26 u34) u9; let u39 := R.transF1 (R.symm 4 23 u36) u1; c10146 u39 u37 u38

theorem bad24_170 : ¬ PathGood 2 4 (codeToTourney 8 75776000) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 75776000 c
  have hm9858 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm10045 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10097 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9835 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm9911 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9934 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9882 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9959 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm10018 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9866 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm9914 : R.eq 14 26 = false := hm2_of hnomono 4 5 7 rfl
  have hm9986 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9939 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm10037 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm10058 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm9875 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm10098 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9937 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm10094 : R.eq 12 23 = false := hm2_of hnomono 5 2 7 rfl
  have hm10002 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9892 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9901 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9918 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9923 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9958 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm10027 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10051 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10060 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10079 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10096 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9861 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9917 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm9978 : R.eq 23 27 = false := hm2_of hnomono 2 7 6 rfl
  have hm9985 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm10100 : R.eq 23 25 = false := hm2_of hnomono 2 7 4 rfl
  have hr9890 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr9897 : R.eq 18 20 = false → R.eq 18 26 = false → R.eq 18 25 = false → R.eq 20 26 = false → R.eq 20 25 = false → R.eq 26 25 = false → False := hr4_of hnorain 3 6 5 7 4 rfl
  have hr9900 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 9 = false → R.eq 27 19 = false → R.eq 27 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 7 6 4 3 rfl
  have hr9965 : R.eq 18 19 = false → R.eq 18 14 = false → R.eq 18 26 = false → R.eq 19 14 = false → R.eq 19 26 = false → R.eq 14 26 = false → False := hr4_of hnorain 3 6 4 5 7 rfl
  have hr9974 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 8 = false → R.eq 26 25 = false → R.eq 26 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 6 5 7 4 2 rfl
  have hr9979 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 18 = false → R.eq 14 13 = false → R.eq 14 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 7 4 5 3 6 rfl
  have hr10048 : R.eq 9 18 = false → R.eq 9 20 = false → R.eq 9 26 = false → R.eq 18 20 = false → R.eq 18 26 = false → R.eq 20 26 = false → False := hr4_of hnorain 4 3 6 5 7 rfl
  have hr10068 : R.eq 25 9 = false → R.eq 25 18 = false → R.eq 25 20 = false → R.eq 9 18 = false → R.eq 9 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 7 4 3 6 5 rfl
  have hr10087 : R.eq 18 20 = false → R.eq 18 12 = false → R.eq 18 23 = false → R.eq 20 12 = false → R.eq 20 23 = false → R.eq 12 23 = false → False := hr4_of hnorain 3 6 5 2 7 rfl
  have hr9841 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 26 25 = false → R.eq 26 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 6 5 7 4 1 rfl
  have hr9870 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr9832 : R.eq 9 18 = false → R.eq 9 20 = false → R.eq 9 10 = false → R.eq 18 20 = false → R.eq 18 10 = false → R.eq 20 10 = false → False := hr4_of hnorain 4 3 6 5 0 rfl
  have hr9940 : R.eq 23 27 = false → R.eq 23 20 = false → R.eq 23 10 = false → R.eq 27 20 = false → R.eq 27 10 = false → R.eq 20 10 = false → False := hr4_of hnorain 2 7 6 5 0 rfl
  have c10123 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm10045; let u2 := hm10097; hr9890 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10124 : R.eq 18 25 = false → R.eq 18 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9911; let u2 := hm9934; hr9897 u0 a1 a0 u1 a2 (R.symmF u2)
  have c10127 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9882; let u1 := hm9959; let u2 := hm10018; hr9900 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10161 : R.eq 14 18 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9866; let u2 := hm9914; hr9965 u1 (R.symmF a0) a1 (R.symmF u0) a2 u2
  have c10168 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9934; let u2 := hm9986; hr9974 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10172 : R.eq 13 25 = false → R.eq 14 18 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9939; let u1 := hm10037; let u2 := hm10058; hr9979 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c10211 : R.eq 9 20 = false → R.eq 9 26 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9875; let u2 := hm9911; hr10048 u1 a0 a1 u0 a2 u2
  have c10227 : R.eq 9 20 = false → R.eq 18 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9875; let u2 := hm10098; hr10068 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c10238 : R.eq 12 18 = false → R.eq 18 23 = false → R.eq 20 23 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9937; let u2 := hm10094; hr10087 u0 (R.symmF a0) a1 (R.symmF u1) a2 u2
  have c10258 : R.eq 18 26 = false → R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9934; let u2 := hm9939; let u3 := of_f (fun u_h => c10124 u_h a0 a2); let u4 := of_f (fun u_h => c10161 u_h a0 a1); R.transC u4 u3 u2
  have c10259 : R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9875; let u1 := hm9934; let u2 := hm9959; let u3 := hm10002; let u4 := hm10018; let u5 := hm10098; let u6 := of_f (fun u_h => c10258 u_h a0 a1); let u7 := R.transF2 (R.symm 18 26 u6) (R.symmF u1); let u8 := R.transF1 (R.symm 18 26 u6) u0; let u9 := of_f (fun u_h => c10227 u_h u7 a1); let u10 := of_f (fun u_h => c10127 u8 u_h a0); R.transC (R.symm 9 20 u9) u10 u3
  have c10260 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9866; let u1 := hm9892; let u2 := hm9901; let u3 := hm9911; let u4 := hm9918; let u5 := hm9923; let u6 := hm9934; let u7 := hm9958; let u8 := hm9986; let u9 := hm10018; let u10 := hm10027; let u11 := hm10045; let u12 := hm10051; let u13 := hm10060; let u14 := hm10079; let u15 := hm10096; let u16 := hm10097; let u17 := of_f (fun u_h => c10259 u_h a0); let u18 := R.transF1 (R.symm 19 26 u17) u0; let u19 := R.transF1 (R.symm 19 26 u17) u9; let u20 := of_f (fun u_h => c10211 u_h u19 u18); let u21 := R.transF1 (R.symm 19 26 u17) u5; let u22 := R.transF1 (R.symm 19 26 u17) u1; let u23 := R.transF1 (R.symm 9 20 u20) u7; let u24 := R.transF1 (R.symm 9 20 u20) u2; let u25 := R.symm 20 7 (r4_2 hr9841 u3 a0 (R.symmF u6) (R.symmF u21) (R.symmF u14)); let u26 := of_f (fun u_h => c10168 u_h u22 a0); let u27 := R.transF1 (R.symm 7 20 u25) u10; let u28 := R.transF1 (R.symm 8 20 u26) u4; let u29 := of_f (fun u_h => c10123 u_h u27 u23); let u30 := R.symm 13 2 (r4_4 hr9870 (R.symmF u16) (R.symmF u24) (R.symmF u28) (R.symmF u13) (R.symmF u15)); R.transC u29 (R.symm 2 13 u30) u12
  exact let u0 := hm9835; let u1 := hm9861; let u2 := hm9875; let u3 := hm9882; let u4 := hm9914; let u5 := hm9917; let u6 := hm9978; let u7 := hm9985; let u8 := hm10002; let u9 := hm10037; let u10 := hm10058; let u11 := hm10094; let u12 := hm10097; let u13 := hm10098; let u14 := hm10100; let u15 := of_f (fun u_h => c10260 u_h); let u16 := R.transF1 (R.symm 20 25 u15) u0; let u17 := R.transF1 (R.symm 20 25 u15) u12; let u18 := R.transF1 u15 u13; let u19 := R.transF2 (R.symm 20 25 u15) (R.symmF u14); let u20 := of_f (fun u_h => c10172 u17 u_h u16); let u21 := R.transF2 u20 u4; let u22 := R.transF1 (R.symm 14 18 u20) u5; let u23 := R.transF1 (R.symm 14 18 u20) u1; let u24 := of_f (fun u_h => c10211 u18 u_h u21); let u25 := r4_2 hr9832 u2 u18 u0 (R.symmF u22) (R.symmF u7); let u26 := of_f (fun u_h => c10238 u23 u_h u19); let u27 := R.transF2 (R.symm 9 26 u24) u3; let u28 := R.transF2 u25 u27; let u29 := R.transF1 (R.symm 18 23 u26) u22; hr9940 u6 (R.symmF u19) (R.symmF u29) (R.symmF u8) (R.symmF u28) (R.symmF u7)

theorem bad24_171 : ¬ PathGood 2 4 (codeToTourney 8 75776256) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 75776256 c
  have hm9829 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9844 : R.eq 18 24 = false := R.symmF (hm2_of hnomono 7 3 6 rfl)
  have hm9987 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm9841 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm10080 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10136 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm10023 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9831 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm9930 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm10057 : R.eq 12 23 = false := hm2_of hnomono 5 2 7 rfl
  have hm10003 : R.eq 14 26 = false := hm2_of hnomono 4 5 7 rfl
  have hm9832 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hm9853 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm10000 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9992 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm10121 : R.eq 23 24 = false := hm2_of hnomono 2 7 3 rfl
  have hm9916 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9985 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm10116 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9973 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm10038 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm10048 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9849 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9975 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9954 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10020 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm10071 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9964 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm9854 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm10119 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9884 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9913 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9923 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9950 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9961 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9969 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10032 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10041 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10047 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm10072 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm9976 : R.eq 23 25 = false := hm2_of hnomono 2 7 4 rfl
  have hm9862 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9942 : R.eq 23 27 = false := hm2_of hnomono 2 7 6 rfl
  have hm10005 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hr9848 : R.eq 24 18 = false → R.eq 24 19 = false → R.eq 24 14 = false → R.eq 18 19 = false → R.eq 18 14 = false → R.eq 19 14 = false → False := hr4_of hnorain 7 3 6 4 5 rfl
  have hr9859 : R.eq 26 27 = false → R.eq 26 17 = false → R.eq 26 2 = false → R.eq 27 17 = false → R.eq 27 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 5 7 6 2 1 rfl
  have hr9891 : R.eq 24 18 = false → R.eq 24 19 = false → R.eq 24 6 = false → R.eq 18 19 = false → R.eq 18 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 7 3 6 4 0 rfl
  have hr9897 : R.eq 18 20 = false → R.eq 18 12 = false → R.eq 18 23 = false → R.eq 20 12 = false → R.eq 20 23 = false → R.eq 12 23 = false → False := hr4_of hnorain 3 6 5 2 7 rfl
  have hr9939 : R.eq 18 19 = false → R.eq 18 14 = false → R.eq 18 26 = false → R.eq 19 14 = false → R.eq 19 26 = false → R.eq 14 26 = false → False := hr4_of hnorain 3 6 4 5 7 rfl
  have hr9956 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 6 = false → R.eq 26 25 = false → R.eq 26 6 = false → R.eq 25 6 = false → False := hr4_of hnorain 6 5 7 4 0 rfl
  have hr9962 : R.eq 9 18 = false → R.eq 9 20 = false → R.eq 9 26 = false → R.eq 18 20 = false → R.eq 18 26 = false → R.eq 20 26 = false → False := hr4_of hnorain 4 3 6 5 7 rfl
  have hr9978 : R.eq 23 24 = false → R.eq 23 18 = false → R.eq 23 19 = false → R.eq 24 18 = false → R.eq 24 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 2 7 3 6 4 rfl
  have hr10008 : R.eq 26 24 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 7 3 1 0 rfl
  have hr10033 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr10046 : R.eq 24 18 = false → R.eq 24 19 = false → R.eq 24 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 7 3 6 4 1 rfl
  have hr10050 : R.eq 25 9 = false → R.eq 25 18 = false → R.eq 25 20 = false → R.eq 9 18 = false → R.eq 9 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 7 4 3 6 5 rfl
  have hr10082 : R.eq 18 20 = false → R.eq 18 26 = false → R.eq 18 25 = false → R.eq 20 26 = false → R.eq 20 25 = false → R.eq 26 25 = false → False := hr4_of hnorain 3 6 5 7 4 rfl
  have hr10083 : R.eq 26 27 = false → R.eq 26 19 = false → R.eq 26 9 = false → R.eq 27 19 = false → R.eq 27 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 7 6 4 3 rfl
  have hr10103 : R.eq 27 19 = false → R.eq 27 14 = false → R.eq 27 12 = false → R.eq 19 14 = false → R.eq 19 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 7 6 4 5 2 rfl
  have hr10104 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 6 = false → R.eq 18 19 = false → R.eq 18 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 5 3 6 4 0 rfl
  have hr10139 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 18 = false → R.eq 14 13 = false → R.eq 14 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 7 4 5 3 6 rfl
  have hr9830 : R.eq 9 18 = false → R.eq 9 20 = false → R.eq 9 10 = false → R.eq 18 20 = false → R.eq 18 10 = false → R.eq 20 10 = false → False := hr4_of hnorain 4 3 6 5 0 rfl
  have hr9855 : R.eq 23 27 = false → R.eq 23 20 = false → R.eq 23 10 = false → R.eq 27 20 = false → R.eq 27 10 = false → R.eq 20 10 = false → False := hr4_of hnorain 2 7 6 5 0 rfl
  have c10143 : R.eq 14 18 = false → R.eq 14 24 = false → R.eq 19 24 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9844; let u2 := hm9987; hr9848 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u0)
  have c10145 : R.eq 2 26 = false → R.eq 2 27 = false → R.eq 17 26 = false → False := fun a0 a1 a2 => let u0 := hm9841; let u1 := hm10080; let u2 := hm10136; hr9859 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10155 : R.eq 6 18 = false → R.eq 6 24 = false → R.eq 19 24 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm9987; let u2 := hm10023; hr9891 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u2)
  have c10157 : R.eq 12 18 = false → R.eq 18 23 = false → R.eq 20 23 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9930; let u2 := hm10057; hr9897 u0 (R.symmF a0) a1 (R.symmF u1) a2 u2
  have c10181 : R.eq 14 18 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9987; let u2 := hm10003; hr9939 u1 (R.symmF a0) a1 (R.symmF u0) a2 u2
  have c10190 : R.eq 6 20 = false → R.eq 6 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9853; let u2 := hm10000; hr9956 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c10195 : R.eq 9 20 = false → R.eq 9 26 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9992; let u2 := hm10000; hr9962 u1 a0 a1 u0 a2 u2
  have c10204 : R.eq 18 23 = false → R.eq 19 23 = false → R.eq 19 24 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm9987; let u2 := hm10121; hr9978 u2 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u1
  have c10226 : R.eq 0 24 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm9916; let u1 := hm9985; let u2 := hm10116; hr10008 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10246 : R.eq 5 20 = false → R.eq 8 13 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9973; let u1 := hm10038; let u2 := hm10048; hr10033 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10256 : R.eq 7 18 = false → R.eq 7 24 = false → R.eq 19 24 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm9849; let u2 := hm9987; hr10046 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u1)
  have c10258 : R.eq 9 20 = false → R.eq 18 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9975; let u2 := hm9992; hr10050 (R.symmF u1) (R.symmF a1) (R.symmF a2) u2 a0 u0
  have c10281 : R.eq 18 25 = false → R.eq 18 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9853; let u2 := hm10000; hr10082 u0 a1 a0 u2 a2 (R.symmF u1)
  have c10282 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9841; let u1 := hm9954; let u2 := hm10020; hr10083 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10301 : R.eq 12 19 = false → R.eq 12 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm10020; let u2 := hm10071; hr10103 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10302 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm9964; let u1 := hm9987; let u2 := hm10023; hr10104 u0 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u2)
  have c10331 : R.eq 13 25 = false → R.eq 14 18 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9964; let u2 := hm10119; hr10139 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) a1 u1
  have c10333 : R.eq 19 26 = true → R.eq 25 27 = true → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9854; let u2 := hm9884; let u3 := hm9913; let u4 := hm9923; let u5 := hm9950; let u6 := hm9954; let u7 := hm9961; let u8 := hm9969; let u9 := hm9973; let u10 := hm9985; let u11 := hm9987; let u12 := hm9992; let u13 := hm10000; let u14 := hm10023; let u15 := hm10032; let u16 := hm10038; let u17 := hm10041; let u18 := hm10047; let u19 := hm10048; let u20 := hm10072; let u21 := hm10080; let u22 := hm10116; let u23 := hm10136; let u24 := R.transF1 (R.symm 19 26 a0) u14; let u25 := R.transF2 (R.symm 19 26 a0) (R.symmF u10); let u26 := R.transF1 (R.symm 19 26 a0) u11; let u27 := R.transF1 (R.symm 19 26 a0) u6; let u28 := R.transF1 a1 u15; let u29 := of_f (fun u_h => c10190 u_h u24 u28); let u30 := of_f (fun u_h => c10281 u_h u26 u28); let u31 := of_f (fun u_h => c10195 u_h u27 u26); let u32 := R.transF2 (R.symm 6 20 u29) u15; let u33 := R.transF2 (R.symm 6 20 u29) (R.symmF u0); let u34 := R.transF2 (R.symm 6 20 u29) (R.symmF u9); let u35 := R.transF1 u30 u1; let u36 := R.transF1 (R.symm 9 20 u31) u3; let u37 := R.transF1 (R.symm 9 20 u31) u4; let u38 := of_f (fun u_h => c10155 u33 u_h u25); let u39 := of_f (fun u_h => c10302 u34 u33 u_h); let u40 := of_f (fun u_h => c10143 u35 u_h u25); let u41 := of_f (fun u_h => c10246 u37 u_h u36); let u42 := R.transF2 u38 u32; let u43 := R.transF1 (R.symm 8 13 u41) (R.symmF u18); let u44 := R.transF2 (R.symm 14 24 u40) u42; let u45 := R.transF1 (R.symm 13 19 u39) u43; let u46 := of_f (fun u_h => c10301 u45 u_h u44); let u47 := R.transF1 u30 u8; let u48 := R.trans 13 19 26 u39 a0; let u49 := R.transF2 u41 u20; let u50 := R.transF1 (R.symm 12 27 u46) u5; let u51 := of_f (fun u_h => c10256 u47 u_h u25); let u52 := R.transF1 (R.symm 13 26 u48) u7; let u53 := R.transF1 (R.symm 13 26 u48) (R.symmF u49); let u54 := of_f (fun u_h => c10145 u_h u50 u53); let u55 := R.transF1 (R.symm 7 24 u51) u17; let u56 := of_f (fun u_h => c10226 u55 u_h u52); R.transC u56 (R.symm 2 26 u54) u2
  have c10334 : R.eq 25 27 = true → False := fun a0 => let u0 := hm9854; let u1 := hm9975; let u2 := hm9987; let u3 := hm9992; let u4 := hm10003; let u5 := hm10032; let u6 := of_t (fun u_h => c10333 u_h a0); let u7 := R.transF1 a0 u5; let u8 := R.transF1 (R.symm 25 27 a0) u1; let u9 := of_f (fun u_h => c10282 u_h u8 u6); let u10 := R.transF1 (R.symm 9 26 u9) (R.symmF u3); let u11 := of_f (fun u_h => c10281 u_h u10 u7); let u12 := of_f (fun u_h => c10181 u_h u10 u6); R.transC u12 u11 u0
  have c10335 : R.eq 18 27 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9841; let u1 := of_t (fun u_h => c10334 u_h); let u2 := R.transF2 (R.symm 18 27 a0) (R.symmF u0); let u3 := of_f (fun u_h => c10281 u_h u2 a1); R.transC (R.symm 18 25 u3) a0 u1
  have c10336 : R.eq 18 26 = false → R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9987; let u2 := hm10003; let u3 := of_f (fun u_h => c10281 u_h a0 a2); let u4 := R.transF1 u3 u0; c10181 u4 a0 a1
  have c10337 : R.eq 19 26 = false → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9853; let u1 := hm9992; let u2 := hm10032; let u3 := of_f (fun u_h => c10336 u_h a0 a1); let u4 := R.transF2 (R.symm 18 26 u3) (R.symmF u0); let u5 := R.transF1 (R.symm 18 26 u3) u1; let u6 := of_f (fun u_h => c10258 u_h u4 a1); let u7 := of_f (fun u_h => c10282 u5 u_h a0); R.transC (R.symm 9 20 u6) u7 u2
  have c10338 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9831; let u1 := hm9854; let u2 := hm9913; let u3 := hm9923; let u4 := hm9930; let u5 := hm9954; let u6 := hm9973; let u7 := hm9976; let u8 := hm9985; let u9 := hm9987; let u10 := hm9992; let u11 := hm10000; let u12 := hm10023; let u13 := hm10032; let u14 := hm10038; let u15 := hm10047; let u16 := hm10048; let u17 := hm10057; let u18 := hm10121; let u19 := of_t (fun u_h => c10335 u_h a0); let u20 := of_f (fun u_h => c10337 u_h a0); let u21 := R.transF2 (R.symm 19 26 u20) (R.symmF u11); let u22 := R.transF1 (R.symm 19 26 u20) u12; let u23 := R.transF2 (R.symm 19 26 u20) (R.symmF u8); let u24 := R.transF1 (R.symm 19 26 u20) u9; let u25 := R.transF1 (R.symm 19 26 u20) u5; let u26 := of_f (fun u_h => c10195 u_h u25 u24); let u27 := of_f (fun u_h => c10190 u_h u22 a0); let u28 := of_f (fun u_h => c10281 u_h u24 a0); let u29 := R.transF1 (R.symm 9 20 u26) u2; let u30 := R.transF1 (R.symm 9 20 u26) u3; let u31 := R.transF2 (R.symm 6 20 u27) u13; let u32 := R.transF2 (R.symm 6 20 u27) (R.symmF u0); let u33 := R.transF2 (R.symm 6 20 u27) (R.symmF u6); let u34 := R.transF1 u28 u1; let u35 := R.transF2 (R.symm 18 25 u28) (R.symmF u7); let u36 := of_f (fun u_h => c10246 u30 u_h u29); let u37 := of_f (fun u_h => c10155 u32 u_h u23); let u38 := of_f (fun u_h => c10302 u33 u32 u_h); let u39 := of_f (fun u_h => c10143 u34 u_h u23); let u40 := of_f (fun u_h => c10204 u35 u_h u23); let u41 := R.transF1 (R.symm 8 13 u36) (R.symmF u15); let u42 := R.transF2 u37 u31; let u43 := R.transF1 (R.symm 13 19 u38) u41; let u44 := R.transF2 (R.symm 14 24 u39) u42; let u45 := R.transF1 (R.symm 19 23 u40) (R.symmF u21); let u46 := of_f (fun u_h => c10157 u_h u35 u45); let u47 := of_f (fun u_h => c10301 u43 u_h u44); R.transC (R.symm 12 18 u46) u47 u19
  exact let u0 := hm9831; let u1 := hm9841; let u2 := hm9862; let u3 := hm9930; let u4 := hm9942; let u5 := hm9973; let u6 := hm9975; let u7 := hm9976; let u8 := hm9992; let u9 := hm10000; let u10 := hm10003; let u11 := hm10005; let u12 := hm10032; let u13 := hm10057; let u14 := hm10071; let u15 := of_f (fun u_h => c10338 u_h); let u16 := R.transF1 (R.symm 20 25 u15) u0; let u17 := R.transF1 (R.symm 20 25 u15) u5; let u18 := R.transF1 u15 u6; let u19 := R.transF2 (R.symm 20 25 u15) (R.symmF u7); let u20 := of_f (fun u_h => c10331 u17 u_h u16); let u21 := R.transF2 u20 u10; let u22 := R.transF1 (R.symm 14 18 u20) u11; let u23 := R.transF1 (R.symm 14 18 u20) u14; let u24 := of_f (fun u_h => c10195 u18 u_h u21); let u25 := r4_2 hr9830 u8 u18 u0 (R.symmF u22) (R.symmF u2); let u26 := of_f (fun u_h => c10157 u23 u_h u19); let u27 := R.transF2 (R.symm 9 26 u24) u1; let u28 := R.transF2 u25 u27; let u29 := R.transF1 (R.symm 18 23 u26) u22; hr9855 u4 (R.symmF u19) (R.symmF u29) (R.symmF u12) (R.symmF u28) (R.symmF u2)

theorem bad24_172 : ¬ PathGood 2 4 (codeToTourney 8 67645984) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67645984 c
  have hm9855 : R.eq 24 26 = false := R.symmF (hm2_of hnomono 5 7 3 rfl)
  have hm9903 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm9962 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm9998 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm10022 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm9858 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm9912 : R.eq 13 26 = false := hm2_of hnomono 3 5 7 rfl
  have hm10043 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9883 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm9927 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9968 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9853 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm9932 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm10073 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9861 : R.eq 13 24 = false := R.symmF (hm2_of hnomono 7 3 5 rfl)
  have hm10019 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm10059 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9983 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10086 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10095 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9890 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10034 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9878 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm10004 : R.eq 12 26 = false := hm2_of hnomono 2 5 7 rfl
  have hm10042 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm9829 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm9867 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm10090 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9835 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9859 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm9911 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9979 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm9989 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9999 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm10008 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10046 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm10064 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10104 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hr9831 : R.eq 9 19 = false → R.eq 9 20 = false → R.eq 9 26 = false → R.eq 19 20 = false → R.eq 19 26 = false → R.eq 20 26 = false → False := hr4_of hnorain 3 4 6 5 7 rfl
  have hr9850 : R.eq 24 9 = false → R.eq 24 19 = false → R.eq 24 20 = false → R.eq 9 19 = false → R.eq 9 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 7 3 4 6 5 rfl
  have hr9879 : R.eq 19 18 = false → R.eq 19 13 = false → R.eq 19 26 = false → R.eq 18 13 = false → R.eq 18 26 = false → R.eq 13 26 = false → False := hr4_of hnorain 4 6 3 5 7 rfl
  have hr9951 : R.eq 13 26 = false → R.eq 13 25 = false → R.eq 13 19 = false → R.eq 26 25 = false → R.eq 26 19 = false → R.eq 25 19 = false → False := hr4_of hnorain 3 5 7 4 6 rfl
  have hr9955 : R.eq 20 26 = false → R.eq 20 25 = false → R.eq 20 8 = false → R.eq 26 25 = false → R.eq 26 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 6 5 7 4 2 rfl
  have hr9966 : R.eq 27 17 = false → R.eq 27 12 = false → R.eq 27 14 = false → R.eq 17 12 = false → R.eq 17 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 7 6 2 5 4 rfl
  have hr9973 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 8 = false → R.eq 13 14 = false → R.eq 13 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 3 5 4 2 rfl
  have hr9980 : R.eq 26 24 = false → R.eq 26 9 = false → R.eq 26 19 = false → R.eq 24 9 = false → R.eq 24 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 5 7 3 4 6 rfl
  have hr10041 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10048 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr10050 : R.eq 8 12 = false → R.eq 8 26 = false → R.eq 8 27 = false → R.eq 12 26 = false → R.eq 12 27 = false → R.eq 26 27 = false → False := hr4_of hnorain 4 2 5 7 6 rfl
  have hr10078 : R.eq 13 26 = false → R.eq 13 25 = false → R.eq 13 8 = false → R.eq 26 25 = false → R.eq 26 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 3 5 7 4 2 rfl
  have hr10091 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 19 = false → R.eq 13 14 = false → R.eq 13 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 7 3 5 4 6 rfl
  have hr9839 : R.eq 26 27 = false → R.eq 26 18 = false → R.eq 26 9 = false → R.eq 27 18 = false → R.eq 27 9 = false → R.eq 18 9 = false → False := hr4_of hnorain 5 7 6 3 4 rfl
  have hr9953 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 6 5 4 2 rfl
  have hr9889 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 13 = false → R.eq 17 5 = false → R.eq 17 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 7 6 2 3 5 rfl
  have hr9833 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have c10112 : R.eq 9 20 = false → R.eq 9 26 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9903; let u2 := hm9962; let u3 := hm9998; let u4 := hm10022; let u5 := r4_4 hr9831 u3 a0 a1 u2 u1; let u6 := R.transF2 (R.symm 19 26 u5) (R.symmF u0); hr9850 (R.symmF u4) (R.symmF u6) (R.symmF a2) u3 a0 u2
  have c10115 : R.eq 13 19 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9912; let u2 := hm10043; hr9879 (R.symmF u0) (R.symmF a0) a2 (R.symmF u2) a1 u1
  have c10159 : R.eq 13 19 = false → R.eq 13 25 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9883; let u1 := hm9912; let u2 := hm9927; hr9951 u1 a1 a0 (R.symmF u2) (R.symmF a2) (R.symmF u0)
  have c10161 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9903; let u1 := hm9927; let u2 := hm9968; hr9955 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10170 : R.eq 12 27 = false → R.eq 14 17 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9932; let u2 := hm10073; hr9966 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10173 : R.eq 8 13 = false → R.eq 8 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9861; let u1 := hm10019; let u2 := hm10059; hr9973 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u2)
  have c10178 : R.eq 9 26 = false → R.eq 19 24 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9998; let u2 := hm10022; hr9980 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10219 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9983; let u1 := hm10086; let u2 := hm10095; hr10041 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10223 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9890; let u1 := hm10034; let u2 := hm10073; hr10048 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10225 : R.eq 8 26 = false → R.eq 8 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9878; let u1 := hm10004; let u2 := hm10042; hr10050 u2 a0 a1 u1 a2 u0
  have c10247 : R.eq 8 13 = false → R.eq 8 26 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9912; let u1 := hm9927; let u2 := hm9968; hr10078 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10256 : R.eq 13 19 = false → R.eq 14 24 = false → R.eq 19 24 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9861; let u2 := hm10019; hr10091 (R.symmF u1) (R.symmF a1) (R.symmF a2) u2 a0 u0
  have c10271 : R.eq 19 26 = true → False := fun a0 => let u0 := hm9855; let u1 := hm9858; let u2 := hm9867; let u3 := hm9878; let u4 := hm9903; let u5 := hm9912; let u6 := hm9983; let u7 := hm9998; let u8 := hm10022; let u9 := hm10086; let u10 := hm10090; let u11 := R.transF2 (R.symm 19 26 a0) (R.symmF u0); let u12 := R.transF1 (R.symm 19 26 a0) u1; let u13 := R.transF1 a0 u5; let u14 := R.transF1 (R.symm 19 26 a0) u7; let u15 := of_f (fun u_h => c10256 u13 u_h u11); let u16 := R.symm 27 9 (r4_4 hr9839 u3 (R.symmF u12) (R.symmF u14) (R.symmF u10) (R.symmF u2)); let u17 := R.transF1 (R.symm 14 24 u15) (R.symmF u9); let u18 := R.transF2 (R.symm 9 27 u16) (R.symmF u6); c10112 u18 u14 u17
  have c10274 : R.eq 13 19 = true → R.eq 20 25 = false → False := fun a0 a1 => let u0 := hm9835; let u1 := hm9861; let u2 := hm9883; let u3 := hm9962; let u4 := hm9968; let u5 := hm9998; let u6 := hm10022; let u7 := of_t (fun u_h => c10271 u_h); let u8 := R.transF2 (R.symm 13 19 a0) u3; let u9 := R.transF2 (R.symm 13 19 a0) u2; let u10 := R.transF2 a0 u1; let u11 := of_f (fun u_h => c10178 u_h u10 u7); let u12 := R.transF1 (R.symm 9 26 u11) u0; let u13 := of_f (fun u_h => c10161 u_h u12 a1); let u14 := of_f (fun u_h => c10247 u_h u12 u9); R.transC (R.symm 8 13 u14) u13 u8
  have c10275 : R.eq 20 25 = false → False := fun a0 => let u0 := hm9829; let u1 := hm9855; let u2 := hm9867; let u3 := hm9912; let u4 := hm9962; let u5 := hm9968; let u6 := hm9998; let u7 := hm10019; let u8 := hm10022; let u9 := hm10043; let u10 := hm10059; let u11 := of_t (fun u_h => c10271 u_h); let u12 := of_t (fun u_h => c10274 u_h a0); let u13 := of_f (fun u_h => c10115 u12 u_h u11); let u14 := of_f (fun u_h => c10159 u12 u_h u11); let u15 := R.transF1 (R.symm 18 26 u13) u2; let u16 := of_f (fun u_h => c10178 u15 u_h u11); let u17 := R.transF1 (R.symm 19 24 u16) u0; let u18 := R.transF1 u14 u5; let u19 := of_f (fun u_h => c10173 u18 u_h u17); let u20 := R.transF2 (R.symm 8 24 u19) u1; let u21 := R.transF1 (R.symm 19 24 u16) (R.symmF u4); let u22 := R.transF2 (R.symm 8 24 u19) (R.symmF u21); c10161 u22 u20 a0
  have c10282 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9859; let u1 := hm9911; let u2 := hm9968; let u3 := hm9979; let u4 := hm9983; let u5 := hm9989; let u6 := hm9999; let u7 := hm10008; let u8 := hm10019; let u9 := hm10042; let u10 := hm10046; let u11 := hm10059; let u12 := hm10064; let u13 := hm10073; let u14 := hm10086; let u15 := hm10095; let u16 := hm10104; let u17 := of_f (fun u_h => c10275 u_h); let u18 := R.transF1 u17 u2; let u19 := R.transF1 u17 u12; let u20 := R.symm 27 8 (r4_2 hr9953 (R.symmF u4) (R.symmF a0) (R.symmF u14) (R.symmF u18) (R.symmF u11)); let u21 := of_f (fun u_h => c10219 u19 u_h a0); let u22 := R.transF1 (R.symm 8 27 u20) u1; let u23 := R.transF1 (R.symm 8 27 u20) (R.symmF u9); let u24 := R.transF1 (R.symm 8 27 u20) u6; let u25 := R.transF1 (R.symm 7 27 u21) u7; let u26 := of_f (fun u_h => c10170 u23 u_h a0); let u27 := of_f (fun u_h => c10223 u_h u25 u22); let u28 := R.transF2 u26 u14; let u29 := R.transF1 (R.symm 14 17 u26) u8; let u30 := R.transF2 (R.symm 0 17 u27) u28; let u31 := R.symm 27 13 (r4_2 hr9889 (R.symmF u13) (R.symmF u24) (R.symmF u3) (R.symmF u29) u10); let u32 := R.symm 27 11 (r4_1 hr9833 (R.symmF u4) (R.symmF u25) (R.symmF u5) (R.symmF u30) (R.symmF u16)); R.transC u32 (R.symm 13 27 u31) u0
  exact let u0 := hm9829; let u1 := hm9835; let u2 := hm9853; let u3 := hm9855; let u4 := hm9912; let u5 := hm9998; let u6 := hm10019; let u7 := hm10022; let u8 := hm10059; let u9 := of_t (fun u_h => c10271 u_h); let u10 := of_f (fun u_h => c10282 u_h); let u11 := R.transF1 (R.symm 14 27 u10) u2; let u12 := R.transF1 (R.symm 14 27 u10) u8; let u13 := of_f (fun u_h => c10225 u_h u12 u11); let u14 := R.transF2 (R.symm 8 26 u13) (R.symmF u3); let u15 := R.transF2 (R.symm 8 26 u13) (R.symmF u4); let u16 := R.transF1 (R.symm 8 26 u13) (R.symmF u1); let u17 := of_f (fun u_h => c10173 u15 u14 u_h); let u18 := of_f (fun u_h => c10178 u16 u_h u9); R.transC u17 (R.symm 19 24 u18) u0

theorem bad24_173 : ¬ PathGood 2 4 (codeToTourney 8 67658528) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 67658528 c
  have hm9837 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm9868 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm9907 : R.eq 14 26 = false := hm2_of hnomono 4 5 7 rfl
  have hm9858 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm9915 : R.eq 13 26 = false := hm2_of hnomono 3 5 7 rfl
  have hm10058 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9882 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm9927 : R.eq 25 26 = false := R.symmF (hm2_of hnomono 5 7 4 rfl)
  have hm9892 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm10014 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm10082 : R.eq 5 23 = false := R.symmF (hm2_of hnomono 7 2 3 rfl)
  have hm9986 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm10086 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9839 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hm9853 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9919 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm10094 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9867 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm9931 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm10100 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9860 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm10077 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm9890 : R.eq 8 19 = false := hm2_of hnomono 2 4 6 rfl
  have hm9958 : R.eq 8 23 = false := R.symmF (hm2_of hnomono 7 2 4 rfl)
  have hm9877 : R.eq 26 27 = false := hm2_of hnomono 5 7 6 rfl
  have hm9930 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9972 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm9891 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9925 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm10050 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9996 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9994 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm10060 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm9902 : R.eq 20 26 = false := hm2_of hnomono 6 5 7 rfl
  have hm10057 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm10084 : R.eq 23 26 = false := R.symmF (hm2_of hnomono 5 7 2 rfl)
  have hm9859 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm9976 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm9990 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10025 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10080 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10109 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hr9876 : R.eq 18 9 = false → R.eq 18 14 = false → R.eq 18 26 = false → R.eq 9 14 = false → R.eq 9 26 = false → R.eq 14 26 = false → False := hr4_of hnorain 6 3 4 5 7 rfl
  have hr9878 : R.eq 19 18 = false → R.eq 19 13 = false → R.eq 19 26 = false → R.eq 18 13 = false → R.eq 18 26 = false → R.eq 13 26 = false → False := hr4_of hnorain 4 6 3 5 7 rfl
  have hr9883 : R.eq 26 25 = false → R.eq 26 19 = false → R.eq 26 18 = false → R.eq 25 19 = false → R.eq 25 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 5 7 4 6 3 rfl
  have hr9897 : R.eq 23 5 = false → R.eq 23 9 = false → R.eq 23 19 = false → R.eq 5 9 = false → R.eq 5 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 7 2 3 4 6 rfl
  have hr9905 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 9 = false → R.eq 17 5 = false → R.eq 17 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 7 6 2 3 4 rfl
  have hr9909 : R.eq 13 26 = false → R.eq 13 25 = false → R.eq 13 6 = false → R.eq 26 25 = false → R.eq 26 6 = false → R.eq 25 6 = false → False := hr4_of hnorain 3 5 7 4 0 rfl
  have hr9936 : R.eq 18 9 = false → R.eq 18 14 = false → R.eq 18 12 = false → R.eq 9 14 = false → R.eq 9 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 6 3 4 5 2 rfl
  have hr9982 : R.eq 18 13 = false → R.eq 18 26 = false → R.eq 18 25 = false → R.eq 13 26 = false → R.eq 13 25 = false → R.eq 26 25 = false → False := hr4_of hnorain 6 3 5 7 4 rfl
  have hr9992 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 6 = false → R.eq 18 9 = false → R.eq 18 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 7 6 3 4 0 rfl
  have hr9993 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 7 = false → R.eq 18 9 = false → R.eq 18 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 7 6 3 4 1 rfl
  have hr10008 : R.eq 25 14 = false → R.eq 25 12 = false → R.eq 25 5 = false → R.eq 14 12 = false → R.eq 14 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 4 5 2 3 rfl
  have hr10010 : R.eq 17 8 = false → R.eq 17 14 = false → R.eq 17 26 = false → R.eq 8 14 = false → R.eq 8 26 = false → R.eq 14 26 = false → False := hr4_of hnorain 6 2 4 5 7 rfl
  have hr10035 : R.eq 23 8 = false → R.eq 23 19 = false → R.eq 23 18 = false → R.eq 8 19 = false → R.eq 8 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 7 2 4 6 3 rfl
  have hr10036 : R.eq 14 26 = false → R.eq 14 27 = false → R.eq 14 18 = false → R.eq 26 27 = false → R.eq 26 18 = false → R.eq 27 18 = false → False := hr4_of hnorain 4 5 7 6 3 rfl
  have hr10085 : R.eq 19 20 = false → R.eq 19 12 = false → R.eq 19 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 4 6 5 2 3 rfl
  have hr10087 : R.eq 19 17 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 6 2 1 0 rfl
  have hr10099 : R.eq 9 19 = false → R.eq 9 20 = false → R.eq 9 11 = false → R.eq 19 20 = false → R.eq 19 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 3 4 6 5 1 rfl
  have hr9830 : R.eq 9 19 = false → R.eq 9 20 = false → R.eq 9 26 = false → R.eq 19 20 = false → R.eq 19 26 = false → R.eq 20 26 = false → False := hr4_of hnorain 3 4 6 5 7 rfl
  have c10121 : R.eq 9 26 = false → R.eq 14 18 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9868; let u2 := hm9907; hr9876 (R.symmF u1) (R.symmF a1) a2 u0 a0 u2
  have c10122 : R.eq 13 19 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9915; let u2 := hm10058; hr9878 (R.symmF u0) (R.symmF a0) a2 (R.symmF u2) a1 u1
  have c10123 : R.eq 18 25 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9882; let u2 := hm9927; hr9883 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10131 : R.eq 5 19 = false → R.eq 9 23 = false → R.eq 19 23 = false → False := fun a0 a1 a2 => let u0 := hm9892; let u1 := hm10014; let u2 := hm10082; hr9897 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c10134 : R.eq 5 27 = false → R.eq 9 17 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9892; let u1 := hm9986; let u2 := hm10086; hr9905 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10136 : R.eq 6 13 = false → R.eq 6 26 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9839; let u1 := hm9915; let u2 := hm9927; hr9909 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10153 : R.eq 9 12 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9853; let u2 := hm9868; hr9936 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c10190 : R.eq 13 25 = false → R.eq 18 25 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9915; let u1 := hm9927; let u2 := hm10058; hr9982 (R.symmF u2) a2 a1 u0 a0 (R.symmF u1)
  have c10196 : R.eq 6 18 = false → R.eq 6 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm9919; let u2 := hm10094; hr9992 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10197 : R.eq 7 18 = false → R.eq 7 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9868; let u2 := hm10094; hr9993 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10208 : R.eq 5 14 = false → R.eq 5 25 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9931; let u2 := hm10100; hr10008 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10210 : R.eq 8 26 = false → R.eq 14 17 = false → R.eq 17 26 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9907; let u2 := hm10077; hr10010 (R.symmF u0) (R.symmF a1) a2 u2 a0 u1
  have c10231 : R.eq 8 18 = false → R.eq 18 23 = false → R.eq 19 23 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9890; let u2 := hm9958; hr10035 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c10232 : R.eq 14 18 = false → R.eq 18 26 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9907; let u2 := hm10094; hr10036 u1 a2 a0 u0 (R.symmF a1) (R.symmF u2)
  have c10266 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm9930; let u1 := hm9972; let u2 := hm10100; hr10085 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10267 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm9891; let u1 := hm9925; let u2 := hm10050; hr10087 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10277 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9972; let u1 := hm9996; let u2 := hm10014; hr10099 u2 a2 a0 u0 (R.symmF a1) (R.symmF u1)
  have c10288 : R.eq 19 26 = true → R.eq 18 25 = false → False := fun a0 a1 => let u0 := hm9858; let u1 := hm9890; let u2 := hm9925; let u3 := hm9986; let u4 := hm9994; let u5 := hm10058; let u6 := hm10060; let u7 := hm10077; let u8 := hm10100; let u9 := R.transF1 (R.symm 19 26 a0) u0; let u10 := R.transF1 (R.symm 19 26 a0) u2; let u11 := R.transF1 (R.symm 19 26 a0) u1; let u12 := of_f (fun u_h => c10190 u_h a1 u9); let u13 := of_f (fun u_h => c10210 u11 u_h u10); let u14 := R.transF1 (R.symm 13 25 u12) u6; let u15 := R.transF1 (R.symm 13 25 u12) u4; let u16 := R.transF1 u13 u3; c10208 u16 u14 u15
  have c10290 : R.eq 18 26 = true → R.eq 19 26 = false → False := fun a0 a1 => let u0 := hm9858; let u1 := hm9868; let u2 := hm9892; let u3 := hm9902; let u4 := hm9907; let u5 := hm9930; let u6 := hm9972; let u7 := hm10014; let u8 := hm10057; let u9 := hm10082; let u10 := hm10084; let u11 := hm10100; let u12 := R.transF1 a0 u4; let u13 := R.transF1 (R.symm 18 26 a0) u1; let u14 := R.transF2 (R.symm 18 26 a0) (R.symmF u10); let u15 := r4_1 hr9830 u7 u13 u6 a1 u3; let u16 := R.transF2 (R.symm 9 20 u15) (R.symmF u5); let u17 := R.transF1 (R.symm 9 20 u15) u2; let u18 := of_f (fun u_h => c10153 u16 u_h u12); let u19 := R.transF2 (R.symm 12 18 u18) u0; let u20 := of_f (fun u_h => c10266 u_h u17 u19); let u21 := R.transF1 (R.symm 12 18 u18) u8; let u22 := R.transF2 u20 u9; c10231 u21 u14 u22
  have c10291 : R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 => let u0 := hm9837; let u1 := hm9839; let u2 := hm9859; let u3 := hm9902; let u4 := hm9907; let u5 := hm9915; let u6 := hm9919; let u7 := hm9927; let u8 := hm9931; let u9 := hm9976; let u10 := hm9986; let u11 := hm9990; let u12 := hm9994; let u13 := hm10014; let u14 := hm10025; let u15 := hm10058; let u16 := hm10060; let u17 := hm10080; let u18 := hm10082; let u19 := hm10084; let u20 := hm10086; let u21 := hm10094; let u22 := hm10100; let u23 := hm10109; let u24 := of_f (fun u_h => c10123 u_h a0 a1); let u25 := of_f (fun u_h => c10122 u_h a0 a1); let u26 := R.transF1 u24 u1; let u27 := R.transF1 u24 u8; let u28 := R.transF1 (R.symm 18 25 u24) u15; let u29 := R.transF1 u24 u17; let u30 := R.transF1 (R.symm 13 19 u25) u12; let u31 := R.transF1 (R.symm 13 19 u25) u2; let u32 := R.transF1 (R.symm 13 19 u25) u16; let u33 := of_f (fun u_h => c10232 u27 a0 u_h); let u34 := of_f (fun u_h => c10121 u_h u27 a0); let u35 := of_f (fun u_h => c10266 u32 u_h u30); let u36 := R.transF1 (R.symm 14 27 u33) u0; let u37 := R.transF2 (R.symm 9 26 u34) (R.symmF u3); let u38 := R.transF1 (R.symm 9 26 u34) u6; let u39 := R.transF2 (R.symm 9 26 u34) (R.symmF u19); let u40 := R.transF2 (R.symm 5 20 u35) u11; let u41 := of_f (fun u_h => c10196 u26 u_h u36); let u42 := of_f (fun u_h => c10197 u29 u_h u36); let u43 := of_f (fun u_h => c10277 u_h u31 u37); let u44 := of_f (fun u_h => c10136 u_h u38 u28); let u45 := of_f (fun u_h => c10131 u32 u39 u_h); let u46 := of_f (fun u_h => c10134 u40 u_h u36); let u47 := R.transF1 (R.symm 7 27 u42) u14; let u48 := R.transF1 u43 u23; let u49 := R.trans 6 13 19 u44 u25; let u50 := R.transF1 u45 u9; let u51 := R.transF1 (R.symm 9 17 u46) u48; let u52 := R.transF1 u41 u47; let u53 := R.transF1 (R.symm 6 19 u49) u52; c10267 u51 u53 u50
  have c10292 : R.eq 19 26 = false → False := fun a0 => let u0 := of_t (fun u_h => c10290 u_h a0); c10291 u0 a0
  exact let u0 := hm9858; let u1 := hm9907; let u2 := hm9931; let u3 := hm10014; let u4 := of_f (fun u_h => c10292 u_h); let u5 := of_f (fun u_h => c10288 u4 u_h); let u6 := R.transF1 (R.symm 19 26 u4) u0; let u7 := R.transF1 (R.symm 19 26 u4) u3; let u8 := R.transF1 u5 u2; c10121 u7 u8 u6

theorem bad24_174 : ¬ PathGood 2 4 (codeToTourney 8 135414272) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 135414272 c
  have hm9840 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm10015 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm10069 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm9836 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9904 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm10043 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm9861 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm9949 : R.eq 24 27 = false := R.symmF (hm2_of hnomono 6 7 3 rfl)
  have hm9867 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm10047 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm9855 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm10012 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm10019 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9878 : R.eq 26 27 = false := R.symmF (hm2_of hnomono 6 7 5 rfl)
  have hm9905 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9853 : R.eq 3 24 = false := R.symmF (hm2_of hnomono 7 3 0 rfl)
  have hm9977 : R.eq 20 27 = false := hm2_of hnomono 5 6 7 rfl
  have hm9868 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm9976 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm10041 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9948 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9902 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm9922 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm9858 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9926 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm9897 : R.eq 20 26 = false := R.symmF (hm2_of hnomono 7 5 6 rfl)
  have hm9961 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm10001 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10049 : R.eq 10 26 = false := R.symmF (hm2_of hnomono 7 5 0 rfl)
  have hm10061 : R.eq 17 27 = false := hm2_of hnomono 2 6 7 rfl
  have hm9847 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9925 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm9964 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9984 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9999 : R.eq 25 27 = false := R.symmF (hm2_of hnomono 6 7 4 rfl)
  have hm10006 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10027 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10055 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9884 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm10014 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hr9852 : R.eq 24 9 = false → R.eq 24 14 = false → R.eq 24 20 = false → R.eq 9 14 = false → R.eq 9 20 = false → R.eq 14 20 = false → False := hr4_of hnorain 7 3 4 5 6 rfl
  have hr9863 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 5 3 4 2 1 rfl
  have hr9870 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 17 = false → R.eq 9 8 = false → R.eq 9 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 5 3 4 2 6 rfl
  have hr9886 : R.eq 27 24 = false → R.eq 27 9 = false → R.eq 27 14 = false → R.eq 24 9 = false → R.eq 24 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 6 7 3 4 5 rfl
  have hr9909 : R.eq 17 18 = false → R.eq 17 9 = false → R.eq 17 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 2 6 3 4 5 rfl
  have hr9934 : R.eq 14 13 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 5 3 1 0 rfl
  have hr9951 : R.eq 27 26 = false → R.eq 27 13 = false → R.eq 27 9 = false → R.eq 26 13 = false → R.eq 26 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 6 7 5 3 4 rfl
  have hr9987 : R.eq 20 27 = false → R.eq 20 24 = false → R.eq 20 3 = false → R.eq 27 24 = false → R.eq 27 3 = false → R.eq 24 3 = false → False := hr4_of hnorain 5 6 7 3 0 rfl
  have hr10029 : R.eq 9 14 = false → R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 20 = false → R.eq 14 27 = false → R.eq 20 27 = false → False := hr4_of hnorain 3 4 5 6 7 rfl
  have hr9994 : R.eq 17 18 = false → R.eq 17 9 = false → R.eq 17 7 = false → R.eq 18 9 = false → R.eq 18 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 2 6 3 4 1 rfl
  have hr10040 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 17 = false → R.eq 13 5 = false → R.eq 13 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 4 5 3 2 6 rfl
  have hr10044 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 14 13 = false → R.eq 14 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 6 4 5 3 0 rfl
  have hr10053 : R.eq 17 19 = false → R.eq 17 14 = false → R.eq 17 10 = false → R.eq 19 14 = false → R.eq 19 10 = false → R.eq 14 10 = false → False := hr4_of hnorain 2 6 4 5 0 rfl
  have hr10066 : R.eq 24 9 = false → R.eq 24 14 = false → R.eq 24 10 = false → R.eq 9 14 = false → R.eq 9 10 = false → R.eq 14 10 = false → False := hr4_of hnorain 7 3 4 5 0 rfl
  have hr10068 : R.eq 9 14 = false → R.eq 9 12 = false → R.eq 9 17 = false → R.eq 14 12 = false → R.eq 14 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 3 4 5 2 6 rfl
  have hr9834 : R.eq 17 27 = false → R.eq 17 25 = false → R.eq 17 14 = false → R.eq 27 25 = false → R.eq 27 14 = false → R.eq 25 14 = false → False := hr4_of hnorain 2 6 7 4 5 rfl
  have hr9879 : R.eq 27 25 = false → R.eq 27 14 = false → R.eq 27 13 = false → R.eq 25 14 = false → R.eq 25 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 6 7 4 5 3 rfl
  have c10087 : R.eq 9 20 = false → R.eq 14 24 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm10015; let u2 := hm10069; hr9852 (R.symmF u1) (R.symmF a1) (R.symmF a2) u0 a0 u2
  have c10089 : R.eq 2 9 = false → R.eq 2 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9904; let u2 := hm10043; hr9863 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10091 : R.eq 8 13 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9861; let u2 := hm10043; hr9870 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c10096 : R.eq 9 27 = false → R.eq 14 24 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm9949; let u2 := hm10015; hr9886 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10103 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm9867; let u2 := hm10047; hr9909 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c10119 : R.eq 0 13 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm10012; let u2 := hm10019; hr9934 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10133 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9878; let u1 := hm9905; let u2 := hm10043; hr9951 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10157 : R.eq 3 20 = false → R.eq 3 27 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9949; let u2 := hm9977; hr9987 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c10160 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm9949; let u2 := hm9977; let u3 := hm10015; let u4 := hm10069; let u5 := r4_4 hr10029 u0 a0 a1 u4 u2; let u6 := R.transF2 (R.symm 14 27 u5) (R.symmF u1); c10087 a0 u6 a2
  have c10164 : R.eq 7 17 = false → R.eq 7 18 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9868; let u2 := hm10047; hr9994 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c10186 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm9977; let u2 := hm10069; hr10029 u0 a0 a1 u2 a2 u1
  have c10197 : R.eq 5 14 = false → R.eq 13 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9976; let u1 := hm10012; let u2 := hm10041; hr10040 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c10199 : R.eq 3 14 = false → R.eq 3 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9948; let u2 := hm10012; hr10044 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10206 : R.eq 10 17 = false → R.eq 10 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9902; let u2 := hm9922; hr10053 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c10215 : R.eq 9 10 = false → R.eq 10 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm9902; let u2 := hm10015; hr10066 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c10217 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm9858; let u2 := hm9926; hr10068 u0 a0 a1 (R.symmF u1) a2 u2
  have c10234 : R.eq 14 27 = true → False := fun a0 => let u0 := hm9840; let u1 := hm9897; let u2 := hm9949; let u3 := hm9961; let u4 := hm10001; let u5 := hm10012; let u6 := hm10015; let u7 := hm10043; let u8 := hm10049; let u9 := hm10061; let u10 := R.transF2 (R.symm 14 27 a0) (R.symmF u2); let u11 := R.transF1 (R.symm 14 27 a0) u5; let u12 := R.transF1 (R.symm 14 27 a0) u0; let u13 := R.transF2 (R.symm 14 27 a0) (R.symmF u9); let u14 := of_f (fun u_h => c10133 u_h u12 u11); let u15 := R.transF2 (R.symm 9 26 u14) (R.symmF u1); let u16 := R.transF2 (R.symm 9 26 u14) (R.symmF u8); let u17 := R.transF2 (R.symm 9 26 u14) (R.symmF u4); let u18 := of_f (fun u_h => c10217 u17 u_h u13); let u19 := of_f (fun u_h => c10160 u15 u12 u_h); let u20 := of_f (fun u_h => c10215 u16 u_h u10); let u21 := R.transF1 (R.symm 9 17 u18) (R.symmF u16); let u22 := R.transF1 (R.symm 20 24 u19) u3; let u23 := R.transF2 (R.symm 10 24 u20) (R.symmF u22); c10206 u21 u23 u13
  have c10235 : R.eq 14 17 = true → R.eq 8 13 = false → False := fun a0 a1 => let u0 := hm9840; let u1 := hm10012; let u2 := hm10043; let u3 := R.transF1 (R.symm 14 17 a0) u0; let u4 := R.transF1 (R.symm 14 17 a0) u1; c10091 a1 u3 u4
  have c10236 : R.eq 13 25 = true → False := fun a0 => let u0 := hm9847; let u1 := hm9904; let u2 := hm9925; let u3 := hm9964; let u4 := hm9984; let u5 := hm9999; let u6 := hm10006; let u7 := hm10012; let u8 := hm10019; let u9 := hm10027; let u10 := hm10043; let u11 := hm10047; let u12 := hm10055; let u13 := hm10061; let u14 := of_t (fun u_h => c10234 u_h); let u15 := R.transF1 (R.symm 13 25 a0) u10; let u16 := R.transF1 a0 u3; let u17 := of_t (fun u_h => c10235 u_h u16); let u18 := r4_1 hr9834 u13 (R.symmF u17) (R.symmF u5) (R.symmF u14) (R.symmF u2); let u19 := R.transF1 u18 u12; let u20 := R.transF1 u18 u15; let u21 := of_f (fun u_h => c10164 u19 u_h u20); let u22 := of_f (fun u_h => c10103 u20 u17 u_h); let u23 := of_f (fun u_h => c10217 u_h u20 u17); let u24 := R.transF1 (R.symm 7 18 u21) u6; let u25 := R.transF1 u22 u24; let u26 := R.transF1 u22 u0; let u27 := R.transF1 u23 u4; let u28 := of_f (fun u_h => c10119 u_h u25 u26); let u29 := of_f (fun u_h => c10089 u27 u_h u16); R.transC u28 (R.symm 2 13 u29) u9
  exact let u0 := hm9853; let u1 := hm9884; let u2 := hm9925; let u3 := hm9948; let u4 := hm9949; let u5 := hm9961; let u6 := hm9999; let u7 := hm10012; let u8 := hm10014; let u9 := hm10015; let u10 := hm10041; let u11 := hm10043; let u12 := hm10061; let u13 := hm10069; let u14 := of_t (fun u_h => c10234 u_h); let u15 := of_t (fun u_h => c10236 u_h); let u16 := R.symm 27 13 (r4_2 hr9879 (R.symmF u6) (R.symmF u14) (R.symmF u2) (R.symmF u15) (R.symmF u7)); let u17 := R.transF1 (R.symm 13 27 u16) u3; let u18 := R.transF1 (R.symm 13 27 u16) u11; let u19 := R.transF2 (R.symm 13 27 u16) (R.symmF u12); let u20 := of_f (fun u_h => c10186 u_h u18 u14); let u21 := of_f (fun u_h => c10096 u18 u_h u14); let u22 := R.transF2 u20 u9; let u23 := R.transF1 u21 u0; let u24 := R.transF1 u21 u8; let u25 := of_f (fun u_h => c10157 u_h u17 u22); let u26 := of_f (fun u_h => c10197 u24 u19 u_h); let u27 := R.transF2 (R.symm 3 20 u25) (R.symmF u5); let u28 := of_f (fun u_h => c10235 u26 u_h); let u29 := of_f (fun u_h => c10199 u23 u27 u_h); R.transC u28 u29 u1

theorem bad24_175 : ¬ PathGood 2 4 (codeToTourney 8 135544832) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 135544832 c
  have hm9852 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm9888 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9987 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm9880 : R.eq 20 26 = false := R.symmF (hm2_of hnomono 7 5 6 rfl)
  have hm9894 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9928 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm9905 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm9971 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9856 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm9929 : R.eq 16 18 = false := R.symmF (hm2_of hnomono 3 6 1 rfl)
  have hm9948 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9966 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9865 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9933 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9961 : R.eq 25 27 = false := R.symmF (hm2_of hnomono 6 7 4 rfl)
  have hm10019 : R.eq 18 27 = false := hm2_of hnomono 3 6 7 rfl
  have hm9917 : R.eq 24 27 = false := R.symmF (hm2_of hnomono 6 7 3 rfl)
  have hm9947 : R.eq 20 27 = false := hm2_of hnomono 5 6 7 rfl
  have hm10016 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm9829 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9906 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm10027 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9913 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9958 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9850 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9952 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9878 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm9962 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm9860 : R.eq 26 27 = false := R.symmF (hm2_of hnomono 6 7 5 rfl)
  have hm9864 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9866 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9887 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9981 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9995 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm10005 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10022 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9867 : R.eq 18 24 = false := R.symmF (hm2_of hnomono 7 3 6 rfl)
  have hm9963 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm9973 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm9989 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10021 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9870 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9846 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9978 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hr9862 : R.eq 26 13 = false → R.eq 26 18 = false → R.eq 26 19 = false → R.eq 13 18 = false → R.eq 13 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 7 5 3 6 4 rfl
  have hr9911 : R.eq 26 20 = false → R.eq 26 19 = false → R.eq 26 7 = false → R.eq 20 19 = false → R.eq 20 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 7 5 6 4 1 rfl
  have hr9925 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 18 = false → R.eq 14 13 = false → R.eq 14 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 7 4 5 3 6 rfl
  have hr9931 : R.eq 9 18 = false → R.eq 9 16 = false → R.eq 9 0 = false → R.eq 18 16 = false → R.eq 18 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 4 3 6 1 0 rfl
  have hr9946 : R.eq 18 19 = false → R.eq 18 7 = false → R.eq 18 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 3 6 4 1 0 rfl
  have hr9956 : R.eq 26 20 = false → R.eq 26 19 = false → R.eq 26 8 = false → R.eq 20 19 = false → R.eq 20 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 7 5 6 4 2 rfl
  have hr9965 : R.eq 18 27 = false → R.eq 18 25 = false → R.eq 18 8 = false → R.eq 27 25 = false → R.eq 27 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 3 6 7 4 2 rfl
  have hr9979 : R.eq 14 20 = false → R.eq 14 27 = false → R.eq 14 24 = false → R.eq 20 27 = false → R.eq 20 24 = false → R.eq 27 24 = false → False := hr4_of hnorain 4 5 6 7 3 rfl
  have hr9994 : R.eq 18 27 = false → R.eq 18 25 = false → R.eq 18 14 = false → R.eq 27 25 = false → R.eq 27 14 = false → R.eq 25 14 = false → False := hr4_of hnorain 3 6 7 4 5 rfl
  have hr9997 : R.eq 19 14 = false → R.eq 19 11 = false → R.eq 19 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 6 4 5 1 0 rfl
  have hr10004 : R.eq 20 19 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 19 9 = false → R.eq 19 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 5 6 4 3 1 rfl
  have hr10010 : R.eq 19 14 = false → R.eq 19 12 = false → R.eq 19 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 4 5 2 1 rfl
  have hr10011 : R.eq 25 14 = false → R.eq 25 20 = false → R.eq 25 17 = false → R.eq 14 20 = false → R.eq 14 17 = false → R.eq 20 17 = false → False := hr4_of hnorain 7 4 5 6 2 rfl
  have hr10015 : R.eq 20 19 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 6 4 1 0 rfl
  have hr10018 : R.eq 26 20 = false → R.eq 26 16 = false → R.eq 26 0 = false → R.eq 20 16 = false → R.eq 20 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 7 5 6 1 0 rfl
  have hr10020 : R.eq 20 27 = false → R.eq 20 25 = false → R.eq 20 8 = false → R.eq 27 25 = false → R.eq 27 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 5 6 7 4 2 rfl
  have hr10023 : R.eq 26 13 = false → R.eq 26 18 = false → R.eq 26 16 = false → R.eq 13 18 = false → R.eq 13 16 = false → R.eq 18 16 = false → False := hr4_of hnorain 7 5 3 6 1 rfl
  have hr9841 : R.eq 20 17 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 6 2 1 0 rfl
  have hr9835 : R.eq 9 18 = false → R.eq 9 27 = false → R.eq 9 26 = false → R.eq 18 27 = false → R.eq 18 26 = false → R.eq 27 26 = false → False := hr4_of hnorain 4 3 6 7 5 rfl
  have hr9882 : R.eq 25 14 = false → R.eq 25 11 = false → R.eq 25 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 4 5 1 0 rfl
  have hr9930 : R.eq 13 18 = false → R.eq 13 27 = false → R.eq 13 25 = false → R.eq 18 27 = false → R.eq 18 25 = false → R.eq 27 25 = false → False := hr4_of hnorain 5 3 6 7 4 rfl
  have hr9859 : R.eq 25 14 = false → R.eq 25 20 = false → R.eq 25 16 = false → R.eq 14 20 = false → R.eq 14 16 = false → R.eq 20 16 = false → False := hr4_of hnorain 7 4 5 6 1 rfl
  have hr9831 : R.eq 27 25 = false → R.eq 27 14 = false → R.eq 27 12 = false → R.eq 25 14 = false → R.eq 25 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 6 7 4 5 2 rfl
  have hr9844 : R.eq 27 24 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 24 5 = false → R.eq 24 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 7 3 2 1 rfl
  have hr9914 : R.eq 14 20 = false → R.eq 14 16 = false → R.eq 14 0 = false → R.eq 20 16 = false → R.eq 20 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 4 5 6 1 0 rfl
  have hr9855 : R.eq 25 8 = false → R.eq 25 2 = false → R.eq 25 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 4 2 1 0 rfl
  have hr9900 : R.eq 13 18 = false → R.eq 13 16 = false → R.eq 13 0 = false → R.eq 18 16 = false → R.eq 18 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 5 3 6 1 0 rfl
  have hr9884 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 5 3 2 1 rfl
  have hr9842 : R.eq 20 27 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 27 25 = false → R.eq 27 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 5 6 7 4 1 rfl
  have hr9834 : R.eq 20 19 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 5 6 4 2 1 rfl
  have hr9830 : R.eq 26 20 = false → R.eq 26 19 = false → R.eq 26 9 = false → R.eq 20 19 = false → R.eq 20 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 7 5 6 4 3 rfl
  have c10032 : R.eq 13 19 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9888; let u2 := hm9987; hr9862 (R.symmF u1) (R.symmF a1) (R.symmF a2) u2 a0 u0
  have c10053 : R.eq 7 20 = false → R.eq 7 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm9894; let u2 := hm9928; hr9911 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10060 : R.eq 13 25 = false → R.eq 14 18 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9905; let u1 := hm9971; let u2 := hm9987; hr9925 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c10063 : R.eq 0 9 = false → R.eq 0 18 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm9856; let u1 := hm9929; let u2 := hm9948; hr9931 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10072 : R.eq 0 18 = false → R.eq 0 19 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9894; let u2 := hm9966; hr9946 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10078 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9880; let u2 := hm9928; hr9956 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10082 : R.eq 8 18 = false → R.eq 8 27 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9933; let u1 := hm9961; let u2 := hm10019; hr9965 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c10091 : R.eq 14 24 = false → R.eq 20 24 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9917; let u1 := hm9947; let u2 := hm10016; hr9979 u2 a2 a0 u1 a1 (R.symmF u0)
  have c10103 : R.eq 14 18 = false → R.eq 18 25 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9905; let u1 := hm9961; let u2 := hm10019; hr9994 u2 a1 (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c10105 : R.eq 0 14 = false → R.eq 0 19 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9906; let u2 := hm10027; hr9997 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10110 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9913; let u1 := hm9928; let u2 := hm9958; hr10004 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10113 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9850; let u2 := hm9952; hr10010 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10114 : R.eq 14 17 = false → R.eq 17 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9878; let u1 := hm9905; let u2 := hm10016; hr10011 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u0)
  have c10117 : R.eq 0 19 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm9894; let u1 := hm9928; let u2 := hm9966; hr10015 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10119 : R.eq 0 20 = false → R.eq 0 26 = false → R.eq 16 26 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm9948; let u2 := hm9962; hr10018 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10120 : R.eq 8 20 = false → R.eq 8 27 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9933; let u1 := hm9947; let u2 := hm9961; hr10020 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10121 : R.eq 13 16 = false → R.eq 16 26 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9888; let u1 := hm9929; let u2 := hm9987; hr10023 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u1)
  have c10128 : R.eq 19 27 = true → R.eq 25 26 = true → False := fun a0 a1 => let u0 := hm9856; let u1 := hm9860; let u2 := hm9864; let u3 := hm9865; let u4 := hm9866; let u5 := hm9878; let u6 := hm9880; let u7 := hm9887; let u8 := hm9905; let u9 := hm9906; let u10 := hm9928; let u11 := hm9929; let u12 := hm9958; let u13 := hm9966; let u14 := hm9981; let u15 := hm9995; let u16 := hm10005; let u17 := hm10019; let u18 := hm10022; let u19 := hm10027; let u20 := R.transF1 a1 u6; let u21 := R.transF1 (R.symm 25 26 a1) u8; let u22 := R.transF1 (R.symm 25 26 a1) u16; let u23 := R.transF1 a1 u2; let u24 := R.transF1 (R.symm 19 27 a0) u3; let u25 := of_f (fun u_h => c10120 u_h u24 u20); let u26 := R.transF1 (R.symm 8 20 u25) u7; let u27 := R.transF2 (R.symm 19 27 a0) (R.symmF u1); let u28 := of_f (fun u_h => c10053 u_h u22 u27); let u29 := R.transF1 (R.symm 7 20 u28) u13; let u30 := R.symm 17 0 (r4_4 hr9841 (R.symmF u5) (R.symmF u26) (R.symmF u29) (R.symmF u4) (R.symmF u14)); let u31 := R.transF2 (R.symm 0 17 u30) u15; let u32 := R.transF1 (R.symm 19 27 a0) u12; let u33 := R.transF1 (R.symm 25 26 a1) u18; let u34 := r4_4 hr9835 u0 u32 u33 u17 (R.symmF u1); let u35 := R.transF1 (R.symm 18 26 u34) u11; let u36 := R.trans 18 26 25 u34 (R.symm 25 26 a1); let u37 := of_f (fun u_h => c10119 u29 u_h u35); let u38 := R.transF1 (R.symm 18 25 u36) u31; let u39 := R.transF2 (R.symm 0 26 u37) (R.symmF u21); hr9882 (R.symmF u8) (R.symmF u23) (R.symmF u38) (R.symmF u9) (R.symmF u39) (R.symmF u19)
  have c10129 : R.eq 18 26 = true → R.eq 25 26 = true → False := fun a0 a1 => let u0 := hm9852; let u1 := hm9864; let u2 := hm9866; let u3 := hm9878; let u4 := hm9887; let u5 := hm9905; let u6 := hm9906; let u7 := hm9928; let u8 := hm9929; let u9 := hm9933; let u10 := hm9966; let u11 := hm9981; let u12 := hm9995; let u13 := hm10005; let u14 := hm10027; let u15 := R.transF1 (R.symm 18 26 a0) (R.symmF u0); let u16 := R.transF1 a1 u1; let u17 := R.transF1 (R.symm 18 26 a0) u8; let u18 := R.transF1 (R.symm 25 26 a1) u5; let u19 := R.trans 18 26 25 a0 (R.symm 25 26 a1); let u20 := R.transF1 (R.symm 25 26 a1) u9; let u21 := of_f (fun u_h => c10078 u_h u20 u15); let u22 := R.transF1 (R.symm 8 20 u21) u4; let u23 := R.transF1 (R.symm 25 26 a1) u13; let u24 := of_f (fun u_h => c10053 u_h u23 u15); let u25 := R.transF1 (R.symm 7 20 u24) u10; let u26 := R.symm 17 0 (r4_4 hr9841 (R.symmF u3) (R.symmF u22) (R.symmF u25) (R.symmF u2) (R.symmF u11)); let u27 := of_f (fun u_h => c10119 u25 u_h u17); let u28 := R.transF2 (R.symm 0 17 u26) u12; let u29 := R.transF2 (R.symm 0 26 u27) (R.symmF u18); let u30 := R.transF1 (R.symm 18 25 u19) u28; hr9882 (R.symmF u5) (R.symmF u16) (R.symmF u30) (R.symmF u6) (R.symmF u29) (R.symmF u14)
  have c10130 : R.eq 25 26 = true → False := fun a0 => let u0 := hm9850; let u1 := hm9864; let u2 := hm9866; let u3 := hm9867; let u4 := hm9878; let u5 := hm9880; let u6 := hm9888; let u7 := hm9905; let u8 := hm9906; let u9 := hm9917; let u10 := hm9928; let u11 := hm9929; let u12 := hm9948; let u13 := hm9952; let u14 := hm9961; let u15 := hm9962; let u16 := hm9963; let u17 := hm9971; let u18 := hm9973; let u19 := hm9981; let u20 := hm9987; let u21 := hm9989; let u22 := hm9995; let u23 := hm10016; let u24 := hm10019; let u25 := hm10021; let u26 := hm10027; let u27 := of_t (fun u_h => c10129 u_h a0); let u28 := of_t (fun u_h => c10128 u_h a0); let u29 := R.transF1 a0 u5; let u30 := R.transF1 a0 u27; let u31 := R.transF1 a0 u6; let u32 := R.transF1 a0 u1; let u33 := R.transF1 a0 u16; let u34 := of_f (fun u_h => c10060 u31 u_h u30); let u35 := r4_1 hr9930 u20 u31 u24 u30 (R.symmF u14); let u36 := R.transF2 (R.symm 14 18 u34) u24; let u37 := R.transF2 (R.symm 14 18 u34) u3; let u38 := R.transF2 (R.symm 14 18 u34) (R.symmF u11); let u39 := R.symm 25 16 (r4_2 hr9859 (R.symmF u7) (R.symmF u29) u23 u38 (R.symmF u15)); let u40 := R.transF2 (R.symm 14 18 u34) (R.symmF u22); let u41 := R.transF1 (R.symm 13 27 u35) u21; let u42 := R.transF2 (R.symm 13 27 u35) (R.symmF u28); let u43 := of_f (fun u_h => c10032 u42 u27 u_h); let u44 := R.symm 27 12 (r4_2 hr9831 (R.symmF u14) (R.symmF u36) (R.symmF u7) (R.symmF u33) (R.symmF u0)); let u45 := of_f (fun u_h => c10091 u37 u_h u36); let u46 := R.transF1 (R.symm 16 25 u39) u12; let u47 := of_f (fun u_h => c10114 u40 u_h u29); let u48 := R.transF1 u43 u16; let u49 := R.transF1 (R.symm 12 27 u44) u13; let u50 := R.transF1 (R.symm 20 24 u45) u10; let u51 := R.symm 14 0 (r4_4 hr9882 (R.symmF u7) (R.symmF u32) (R.symmF u46) (R.symmF u8) (R.symmF u26)); let u52 := R.transF2 (R.symm 0 14 u51) u23; let u53 := R.transF1 u47 u46; let u54 := R.symm 20 2 (r4_1 hr9841 (R.symmF u4) (R.symmF u52) (R.symmF u2) (R.symmF u53) (R.symmF u19)); let u55 := R.transF2 (R.symm 2 20 u54) (R.symmF u23); let u56 := of_f (fun u_h => c10113 u55 u_h u48); let u57 := R.symm 24 2 (r4_4 hr9844 (R.symmF u9) (R.symmF u41) (R.symmF u49) (R.symmF u18) (R.symmF u25)); R.transC (R.symm 2 19 u56) u57 u50
  have c10132 : R.eq 14 16 = false → R.eq 0 20 = false → R.eq 14 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 a3 => let u0 := hm9905; let u1 := hm9948; let u2 := hm9962; let u3 := hm10016; let u4 := of_t (fun u_h => c10130 u_h); let u5 := R.symm 14 0 (r4_2 hr9914 u3 a0 (R.symmF u2) (R.symmF a1) (R.symmF u1)); let u6 := R.symm 25 16 (r4_2 hr9859 (R.symmF u0) (R.symmF a3) u3 a0 (R.symmF u2)); let u7 := R.transF2 (R.symm 0 14 u5) a2; let u8 := R.transF2 (R.symm 16 25 u6) u4; c10119 a1 u7 u8
  have c10133 : R.eq 14 26 = false → R.eq 0 20 = false → R.eq 18 26 = false → R.eq 20 25 = false → False := fun a0 a1 a2 a3 => let u0 := hm9971; let u1 := of_f (fun u_h => c10132 u_h a1 a0 a3); let u2 := R.transF1 (R.symm 14 16 u1) u0; let u3 := R.transF2 u1 a0; c10121 u2 u3 a2
  have c10134 : R.eq 0 20 = false → R.eq 8 20 = true → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9860; let u2 := hm9866; let u3 := hm9870; let u4 := hm9878; let u5 := hm9887; let u6 := hm9905; let u7 := hm9929; let u8 := hm9933; let u9 := hm9948; let u10 := hm9958; let u11 := hm9962; let u12 := hm9966; let u13 := hm9971; let u14 := hm9981; let u15 := hm9987; let u16 := hm9989; let u17 := hm9995; let u18 := hm10005; let u19 := hm10016; let u20 := hm10019; let u21 := hm10021; let u22 := R.transF1 a1 a0; let u23 := R.transF2 a1 u8; let u24 := of_f (fun u_h => c10133 u_h a0 a2 u23); let u25 := R.transF1 (R.symm 8 20 a1) u5; let u26 := R.transF2 (R.symm 14 26 u24) u1; let u27 := R.transF2 (R.symm 14 26 u24) (R.symmF a2); let u28 := R.symm 17 0 (r4_4 hr9841 (R.symmF u4) (R.symmF u25) (R.symmF a0) (R.symmF u2) (R.symmF u14)); let u29 := of_f (fun u_h => c10103 u27 u_h u26); let u30 := R.transF2 (R.symm 0 17 u28) u17; let u31 := R.transF1 (R.symm 18 25 u29) u30; let u32 := R.transF1 u29 u18; let u33 := R.symm 25 2 (r4_1 hr9855 (R.symmF u8) (R.symmF u31) (R.symmF u5) (R.symmF u22) (R.symmF u14)); let u34 := of_f (fun u_h => c10072 u30 u_h u32); let u35 := R.transF2 (R.symm 0 19 u34) (R.symmF u0); let u36 := R.transF2 (R.symm 0 19 u34) (R.symmF u10); let u37 := r4_1 hr9914 u19 (R.symmF u35) (R.symmF u11) (R.symmF a0) (R.symmF u9); let u38 := of_f (fun u_h => c10063 u36 u30 u_h); let u39 := R.transF1 (R.symm 14 16 u37) u13; let u40 := R.trans 9 16 14 u38 (R.symm 14 16 u37); let u41 := R.symm 13 0 (r4_2 hr9900 u15 u39 (R.symmF u7) (R.symmF u30) (R.symmF u9)); let u42 := R.transF1 (R.symm 9 14 u40) u3; let u43 := R.transF1 (R.symm 0 13 u41) (R.symmF u14); let u44 := R.symm 14 2 (r4_2 hr9884 (R.symmF u13) (R.symmF u42) (R.symmF u16) (R.symmF u43) (R.symmF u21)); R.transC (R.symm 2 14 u44) u33 u6
  have c10135 : R.eq 8 20 = true → R.eq 18 26 = false → False := fun a0 a1 => let u0 := hm9846; let u1 := hm9860; let u2 := hm9864; let u3 := hm9888; let u4 := hm9928; let u5 := hm9947; let u6 := hm9961; let u7 := hm9966; let u8 := hm9978; let u9 := hm9987; let u10 := hm10005; let u11 := hm10016; let u12 := hm10022; let u13 := hm10027; let u14 := of_f (fun u_h => c10134 u_h a0 a1); let u15 := R.transF2 (R.symm 0 20 u14) (R.symmF u11); let u16 := R.transF2 (R.symm 0 20 u14) (R.symmF u4); let u17 := R.transF1 (R.symm 0 20 u14) (R.symmF u0); let u18 := of_f (fun u_h => c10105 u15 u16 u_h); let u19 := R.transF2 u18 u2; let u20 := of_f (fun u_h => c10032 u_h a1 u19); let u21 := R.transF1 (R.symm 13 19 u20) u8; let u22 := of_f (fun u_h => c10110 u21 u17 u_h); let u23 := R.transF2 u22 u12; let u24 := R.transF1 (R.symm 0 20 u14) (R.symmF u7); let u25 := of_f (fun u_h => c10053 u24 u_h u19); let u26 := R.symm 27 7 (r4_4 hr9842 u5 u23 (R.symmF u24) (R.symmF u6) (R.symmF u10)); R.transC (R.symm 7 26 u25) u26 u1
  have c10136 : R.eq 0 20 = true → R.eq 18 26 = false → False := fun a0 a1 => let u0 := hm9846; let u1 := hm9860; let u2 := hm9864; let u3 := hm9888; let u4 := hm9928; let u5 := hm9978; let u6 := hm9987; let u7 := hm10016; let u8 := hm10022; let u9 := hm10027; let u10 := of_t (fun u_h => c10135 u_h a1); let u11 := R.transF2 (R.symm 0 20 a0) (R.symmF u7); let u12 := R.transF2 (R.symm 0 20 a0) (R.symmF u4); let u13 := R.transF1 (R.symm 0 20 a0) (R.symmF u0); let u14 := of_f (fun u_h => c10105 u11 u12 u_h); let u15 := R.transF2 u14 u2; let u16 := of_f (fun u_h => c10078 u10 u_h u15); let u17 := R.transF2 (R.symm 8 26 u16) u1; let u18 := of_f (fun u_h => c10120 u10 u17 u_h); let u19 := R.transF1 u18 u8; let u20 := of_f (fun u_h => c10032 u_h a1 u15); let u21 := of_f (fun u_h => c10110 u_h u13 u19); R.transC u21 (R.symm 13 19 u20) u5
  have c10137 : R.eq 0 19 = true → R.eq 18 26 = false → False := fun a0 a1 => let u0 := hm9829; let u1 := hm9852; let u2 := hm9865; let u3 := hm9870; let u4 := hm9887; let u5 := hm9928; let u6 := hm9929; let u7 := hm9948; let u8 := hm9958; let u9 := hm9962; let u10 := hm9971; let u11 := hm9981; let u12 := hm9987; let u13 := hm9989; let u14 := hm10016; let u15 := hm10021; let u16 := of_t (fun u_h => c10135 u_h a1); let u17 := of_t (fun u_h => c10136 u_h a1); let u18 := R.transF2 (R.symm 0 19 a0) (R.symmF u0); let u19 := R.transF2 (R.symm 0 19 a0) (R.symmF u1); let u20 := R.transF2 (R.symm 0 19 a0) (R.symmF u8); let u21 := R.transF1 (R.symm 0 19 a0) (R.symmF u11); let u22 := r4_1 hr9914 u14 (R.symmF u18) (R.symmF u9) (R.symmF u17) (R.symmF u7); let u23 := of_f (fun u_h => c10063 u20 u19 u_h); let u24 := R.symm 20 2 (r4_2 hr9834 (R.symmF u5) (R.symmF u16) (R.symmF u2) (R.symmF u21) (R.symmF u4)); let u25 := R.transF1 (R.symm 14 16 u22) u10; let u26 := R.trans 9 16 14 u23 (R.symm 14 16 u22); let u27 := R.transF2 (R.symm 2 20 u24) (R.symmF u14); let u28 := R.symm 13 0 (r4_2 hr9900 u12 u25 (R.symmF u6) (R.symmF u19) (R.symmF u7)); let u29 := R.transF1 (R.symm 9 14 u26) u3; let u30 := R.symm 13 2 (r4_4 hr9884 (R.symmF u10) (R.symmF u29) (R.symmF u27) (R.symmF u13) (R.symmF u15)); R.transC u28 (R.symm 2 13 u30) u11
  have c10138 : R.eq 18 26 = false → False := fun a0 => let u0 := hm9829; let u1 := hm9860; let u2 := hm10005; let u3 := of_t (fun u_h => c10137 u_h a0); let u4 := of_t (fun u_h => c10136 u_h a0); let u5 := of_t (fun u_h => c10135 u_h a0); let u6 := of_f (fun u_h => c10117 u3 u4 u_h); let u7 := R.transF2 u6 u2; let u8 := of_f (fun u_h => c10120 u5 u_h u7); let u9 := R.transF2 (R.symm 8 27 u8) (R.symmF u1); let u10 := of_f (fun u_h => c10078 u5 u9 u_h); let u11 := of_f (fun u_h => c10133 u_h u4 a0 u7); R.transC u11 (R.symm 19 26 u10) u0
  have c10197 : R.eq 8 20 = false → False := fun a0 => let u0 := hm9852; let u1 := hm9856; let u2 := hm9860; let u3 := hm9880; let u4 := hm9928; let u5 := hm9958; let u6 := hm10022; let u7 := of_f (fun u_h => c10138 u_h); let u8 := R.transF1 (R.symm 18 26 u7) (R.symmF u0); let u9 := R.transF1 (R.symm 18 26 u7) u1; let u10 := R.symm 20 9 (r4_4 hr9830 (R.symmF u3) (R.symmF u8) (R.symmF u9) (R.symmF u4) (R.symmF u5)); let u11 := R.transF2 u10 u6; let u12 := of_f (fun u_h => c10078 a0 u_h u8); let u13 := of_f (fun u_h => c10120 a0 u_h u11); R.transC (R.symm 8 26 u12) u13 u2
  exact let u0 := hm9880; let u1 := hm9947; let u2 := hm10019; let u3 := of_t (fun u_h => c10130 u_h); let u4 := of_f (fun u_h => c10138 u_h); let u5 := R.transF2 (R.symm 18 26 u4) (R.symmF u0); let u6 := R.transF2 (R.symm 18 26 u4) (R.symmF u3); let u7 := of_f (fun u_h => c10197 u_h); let u8 := R.transF2 (R.symm 8 20 u7) u1; let u9 := R.transF2 (R.symm 8 20 u7) (R.symmF u5); c10082 u9 u8 u6

theorem bad24_176 : ¬ PathGood 2 4 (codeToTourney 8 135544864) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 135544864 c
  have hm9848 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9926 : R.eq 24 27 = false := R.symmF (hm2_of hnomono 6 7 3 rfl)
  have hm9984 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9859 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm10013 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm10018 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm9856 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm9982 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm10047 : R.eq 18 27 = false := hm2_of hnomono 3 6 7 rfl
  have hm9881 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm9961 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm10045 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm9987 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10051 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9869 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9940 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm9863 : R.eq 26 27 = false := R.symmF (hm2_of hnomono 6 7 5 rfl)
  have hm9957 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9910 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm9997 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9853 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm9897 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9992 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9829 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9852 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9883 : R.eq 20 26 = false := R.symmF (hm2_of hnomono 7 5 6 rfl)
  have hm9971 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9945 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9964 : R.eq 20 27 = false := hm2_of hnomono 5 6 7 rfl
  have hm9985 : R.eq 25 27 = false := R.symmF (hm2_of hnomono 6 7 4 rfl)
  have hm9891 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9870 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9871 : R.eq 18 24 = false := R.symmF (hm2_of hnomono 7 3 6 rfl)
  have hm9886 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm10006 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10029 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9858 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm9980 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10049 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hr9882 : R.eq 27 24 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 7 3 1 0 rfl
  have hr9895 : R.eq 13 18 = false → R.eq 13 17 = false → R.eq 13 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 5 3 6 2 0 rfl
  have hr9905 : R.eq 8 5 = false → R.eq 8 18 = false → R.eq 8 27 = false → R.eq 5 18 = false → R.eq 5 27 = false → R.eq 18 27 = false → False := hr4_of hnorain 4 2 3 6 7 rfl
  have hr9911 : R.eq 14 20 = false → R.eq 14 17 = false → R.eq 14 5 = false → R.eq 20 17 = false → R.eq 20 5 = false → R.eq 17 5 = false → False := hr4_of hnorain 4 5 6 2 3 rfl
  have hr9924 : R.eq 26 12 = false → R.eq 26 5 = false → R.eq 26 18 = false → R.eq 12 5 = false → R.eq 12 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 7 5 2 3 6 rfl
  have hr9932 : R.eq 20 19 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 5 6 4 2 3 rfl
  have hr9933 : R.eq 27 26 = false → R.eq 27 12 = false → R.eq 27 1 = false → R.eq 26 12 = false → R.eq 26 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 6 7 5 2 0 rfl
  have hr9937 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 18 = false → R.eq 14 13 = false → R.eq 14 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 7 4 5 3 6 rfl
  have hr9963 : R.eq 18 19 = false → R.eq 18 7 = false → R.eq 18 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 3 6 4 1 0 rfl
  have hr9973 : R.eq 19 14 = false → R.eq 19 12 = false → R.eq 19 1 = false → R.eq 14 12 = false → R.eq 14 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 6 4 5 2 0 rfl
  have hr9977 : R.eq 26 20 = false → R.eq 26 19 = false → R.eq 26 8 = false → R.eq 20 19 = false → R.eq 20 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 7 5 6 4 2 rfl
  have hr9990 : R.eq 26 20 = false → R.eq 26 17 = false → R.eq 26 5 = false → R.eq 20 17 = false → R.eq 20 5 = false → R.eq 17 5 = false → False := hr4_of hnorain 7 5 6 2 3 rfl
  have hr10039 : R.eq 27 26 = false → R.eq 27 12 = false → R.eq 27 2 = false → R.eq 26 12 = false → R.eq 26 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 7 5 2 1 rfl
  have hr10048 : R.eq 20 27 = false → R.eq 20 25 = false → R.eq 20 8 = false → R.eq 27 25 = false → R.eq 27 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 5 6 7 4 2 rfl
  have hr9880 : R.eq 26 13 = false → R.eq 26 18 = false → R.eq 26 17 = false → R.eq 13 18 = false → R.eq 13 17 = false → R.eq 18 17 = false → False := hr4_of hnorain 7 5 3 6 2 rfl
  have hr9836 : R.eq 5 18 = false → R.eq 5 27 = false → R.eq 5 26 = false → R.eq 18 27 = false → R.eq 18 26 = false → R.eq 27 26 = false → False := hr4_of hnorain 2 3 6 7 5 rfl
  have hr9832 : R.eq 27 25 = false → R.eq 27 8 = false → R.eq 27 5 = false → R.eq 25 8 = false → R.eq 25 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 7 4 2 3 rfl
  have hr9830 : R.eq 26 20 = false → R.eq 26 19 = false → R.eq 26 9 = false → R.eq 20 19 = false → R.eq 20 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 7 5 6 4 3 rfl
  have c10066 : R.eq 0 24 = false → R.eq 0 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9926; let u2 := hm9984; hr9882 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10071 : R.eq 1 13 = false → R.eq 1 18 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm10013; let u2 := hm10018; hr9895 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10079 : R.eq 5 27 = false → R.eq 8 18 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9856; let u1 := hm9982; let u2 := hm10047; hr9905 (R.symmF u1) a1 a2 u0 a0 u2
  have c10082 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9881; let u1 := hm9961; let u2 := hm10045; hr9911 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c10092 : R.eq 5 26 = false → R.eq 12 18 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9856; let u1 := hm9987; let u2 := hm10051; hr9924 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) a1 u0
  have c10096 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9869; let u1 := hm9940; let u2 := hm9982; hr9932 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10097 : R.eq 1 26 = false → R.eq 1 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9957; let u2 := hm9987; hr9933 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10100 : R.eq 13 25 = false → R.eq 14 18 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9910; let u1 := hm9997; let u2 := hm10013; hr9937 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c10116 : R.eq 0 18 = false → R.eq 0 19 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9897; let u2 := hm9992; hr9963 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c10122 : R.eq 1 14 = false → R.eq 1 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9852; let u2 := hm9957; hr9973 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10126 : R.eq 8 20 = false → R.eq 8 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9869; let u1 := hm9883; let u2 := hm9940; hr9977 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10132 : R.eq 5 20 = false → R.eq 5 26 = false → R.eq 17 26 = false → False := fun a0 a1 a2 => let u0 := hm9881; let u1 := hm9883; let u2 := hm9961; hr9990 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10169 : R.eq 2 26 = false → R.eq 2 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9971; let u2 := hm9987; hr10039 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10174 : R.eq 8 20 = false → R.eq 8 27 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9945; let u1 := hm9964; let u2 := hm9985; hr10048 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10184 : R.eq 18 26 = true → R.eq 8 26 = false → False := fun a0 a1 => let u0 := hm9853; let u1 := hm9856; let u2 := hm9964; let u3 := hm9982; let u4 := hm10018; let u5 := hm10047; let u6 := R.transF1 (R.symm 18 26 a0) (R.symmF u0); let u7 := R.transF1 a0 a1; let u8 := R.transF1 (R.symm 18 26 a0) u1; let u9 := R.transF1 (R.symm 18 26 a0) u4; let u10 := of_f (fun u_h => c10132 u_h u8 u9); let u11 := R.transF2 (R.symm 5 20 u10) u2; let u12 := of_f (fun u_h => c10126 u_h a1 u6); let u13 := R.transF2 (R.symm 8 20 u12) u2; c10079 u11 u7 u13
  have c10185 : R.eq 25 26 = true → False := fun a0 => let u0 := hm9852; let u1 := hm9856; let u2 := hm9883; let u3 := hm9891; let u4 := hm9945; let u5 := hm9961; let u6 := hm9987; let u7 := hm9997; let u8 := hm10013; let u9 := hm10018; let u10 := hm10045; let u11 := hm10051; let u12 := R.transF1 a0 u3; let u13 := R.transF1 (R.symm 25 26 a0) u4; let u14 := of_t (fun u_h => c10184 u_h u13); let u15 := R.transF1 a0 u14; let u16 := of_f (fun u_h => c10100 u12 u_h u15); let u17 := R.transF1 (R.symm 14 18 u16) u0; let u18 := of_f (fun u_h => c10092 u_h u17 u14); let u19 := R.transF2 (R.symm 5 26 u18) (R.symmF u2); let u20 := R.transF1 (R.symm 5 26 u18) (R.symmF u5); let u21 := r4_4 hr9880 (R.symmF u3) (R.symmF u14) (R.symmF u20) u8 (R.symmF u9); let u22 := R.transF1 (R.symm 13 17 u21) (R.symmF u7); let u23 := of_f (fun u_h => c10082 u_h u19 u22); R.transC u23 u16 u1
  have c10186 : R.eq 5 20 = false → R.eq 8 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9940; let u2 := hm9961; let u3 := hm9982; let u4 := hm10045; let u5 := of_f (fun u_h => c10082 u_h a0 a2); let u6 := of_f (fun u_h => c10096 u_h a0 a1); R.transC (R.symm 5 14 u5) u6 u0
  have c10187 : R.eq 5 20 = true → R.eq 18 26 = false → False := fun a0 a1 => let u0 := hm9856; let u1 := hm9863; let u2 := hm9883; let u3 := hm9964; let u4 := hm10047; let u5 := R.transF2 (R.symm 5 20 a0) u3; let u6 := r4_2 hr9836 u0 u5 u4 a1 (R.symmF u1); R.transC (R.symm 5 20 a0) u6 u2
  have c10188 : R.eq 17 26 = false → R.eq 18 26 = false → False := fun a0 a1 => let u0 := hm9863; let u1 := hm9891; let u2 := hm9945; let u3 := hm9964; let u4 := hm9982; let u5 := hm9985; let u6 := hm9997; let u7 := hm10013; let u8 := hm10018; let u9 := of_t (fun u_h => c10185 u_h); let u10 := r4_4 hr9880 (R.symmF u1) (R.symmF a1) (R.symmF a0) u7 (R.symmF u8); let u11 := of_t (fun u_h => c10187 u_h a1); let u12 := R.transF1 (R.symm 13 17 u10) (R.symmF u6); let u13 := of_f (fun u_h => c10132 u11 u_h a0); let u14 := of_f (fun u_h => c10186 u11 u_h u12); let u15 := R.transF2 (R.symm 5 26 u13) u0; let u16 := R.transF2 (R.symm 5 26 u13) (R.symmF u9); let u17 := R.transF2 (R.symm 8 20 u14) u3; hr9832 (R.symmF u5) (R.symmF u17) (R.symmF u15) (R.symmF u2) (R.symmF u16) (R.symmF u4)
  have c10189 : R.eq 18 26 = false → False := fun a0 => let u0 := hm9852; let u1 := hm9853; let u2 := hm9856; let u3 := hm9859; let u4 := hm9863; let u5 := hm9870; let u6 := hm9871; let u7 := hm9886; let u8 := hm9891; let u9 := hm9926; let u10 := hm9957; let u11 := hm9961; let u12 := hm9984; let u13 := hm9985; let u14 := hm9987; let u15 := hm9992; let u16 := hm9997; let u17 := hm10006; let u18 := hm10013; let u19 := hm10018; let u20 := hm10029; let u21 := hm10047; let u22 := hm10051; let u23 := of_f (fun u_h => c10188 u_h a0); let u24 := R.transF1 (R.symm 17 26 u23) u3; let u25 := R.transF1 u23 u8; let u26 := R.transF1 (R.symm 17 26 u23) u5; let u27 := R.transF1 (R.symm 17 26 u23) u11; let u28 := of_f (fun u_h => c10092 u27 u_h a0); let u29 := r4_1 hr9836 u2 u27 u21 a0 (R.symmF u4); let u30 := R.transF2 (R.symm 12 18 u28) u21; let u31 := R.transF1 (R.symm 12 18 u28) u10; let u32 := R.transF2 (R.symm 12 18 u28) u1; let u33 := R.transF1 (R.symm 12 18 u28) (R.symmF u0); let u34 := R.transF1 (R.symm 5 27 u29) u7; let u35 := of_f (fun u_h => c10169 u26 u_h u30); let u36 := of_f (fun u_h => c10097 u24 u_h u30); let u37 := of_f (fun u_h => c10071 u_h u31 u25); let u38 := R.transF1 (R.symm 2 27 u35) u17; let u39 := R.transF1 u36 u38; let u40 := R.transF2 (R.symm 1 27 u36) (R.symmF u13); let u41 := R.transF2 u37 u40; let u42 := R.transF2 (R.symm 1 13 u37) u16; let u43 := of_f (fun u_h => c10066 u_h u38 u34); let u44 := of_f (fun u_h => c10100 u41 u33 u_h); let u45 := of_f (fun u_h => c10122 u42 u_h u32); let u46 := R.transF2 (R.symm 0 24 u43) (R.symmF u6); let u47 := R.transF1 u44 u20; let u48 := R.transF1 (R.symm 1 19 u45) u39; c10116 u46 u48 u47
  exact let u0 := hm9853; let u1 := hm9858; let u2 := hm9863; let u3 := hm9883; let u4 := hm9940; let u5 := hm9980; let u6 := hm10049; let u7 := of_f (fun u_h => c10189 u_h); let u8 := of_f (fun u_h => c10184 u7 u_h); let u9 := R.transF1 (R.symm 18 26 u7) (R.symmF u0); let u10 := R.transF1 (R.symm 18 26 u7) u1; let u11 := R.transF2 (R.symm 8 26 u8) u2; let u12 := R.transF2 (R.symm 8 26 u8) (R.symmF u3); let u13 := R.symm 20 9 (r4_4 hr9830 (R.symmF u3) (R.symmF u9) (R.symmF u10) (R.symmF u4) (R.symmF u5)); let u14 := of_f (fun u_h => c10174 u12 u11 u_h); R.transC u13 u14 u6

theorem bad24_177 : ¬ PathGood 2 4 (codeToTourney 8 135545088) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 135545088 c
  have hm9853 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9916 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm9974 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9856 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm9893 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm9858 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm9964 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm10029 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm9933 : R.eq 8 23 = false := R.symmF (hm2_of hnomono 7 2 4 rfl)
  have hm10046 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm9850 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9926 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm10066 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9877 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9949 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm9981 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9998 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm10022 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10014 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9988 : R.eq 25 27 = false := R.symmF (hm2_of hnomono 6 7 4 rfl)
  have hm10064 : R.eq 18 27 = false := hm2_of hnomono 3 6 7 rfl
  have hm9866 : R.eq 26 27 = false := R.symmF (hm2_of hnomono 6 7 5 rfl)
  have hm9990 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10018 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9835 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9861 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm9901 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9992 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9961 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9886 : R.eq 20 26 = false := R.symmF (hm2_of hnomono 7 5 6 rfl)
  have hm9895 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9944 : R.eq 23 27 = false := R.symmF (hm2_of hnomono 6 7 2 rfl)
  have hm9967 : R.eq 20 27 = false := hm2_of hnomono 5 6 7 rfl
  have hm10020 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm10038 : R.eq 10 26 = false := R.symmF (hm2_of hnomono 7 5 0 rfl)
  have hm9871 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10009 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10048 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9938 : R.eq 1 23 = false := R.symmF (hm2_of hnomono 7 2 0 rfl)
  have hm9955 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm9982 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm10050 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm10061 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hr9922 : R.eq 25 14 = false → R.eq 25 12 = false → R.eq 25 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 7 4 5 2 1 rfl
  have hr9928 : R.eq 18 19 = false → R.eq 18 14 = false → R.eq 18 10 = false → R.eq 19 14 = false → R.eq 19 10 = false → R.eq 14 10 = false → False := hr4_of hnorain 3 6 4 5 0 rfl
  have hr9931 : R.eq 18 17 = false → R.eq 18 8 = false → R.eq 18 7 = false → R.eq 17 8 = false → R.eq 17 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 3 6 2 4 1 rfl
  have hr9946 : R.eq 23 8 = false → R.eq 23 14 = false → R.eq 23 10 = false → R.eq 8 14 = false → R.eq 8 10 = false → R.eq 14 10 = false → False := hr4_of hnorain 7 2 4 5 0 rfl
  have hr9958 : R.eq 25 9 = false → R.eq 25 4 = false → R.eq 25 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 4 3 1 0 rfl
  have hr10007 : R.eq 20 19 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 5 6 4 3 2 rfl
  have hr10019 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 4 5 3 2 rfl
  have hr10023 : R.eq 14 12 = false → R.eq 14 2 = false → R.eq 14 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 5 2 1 0 rfl
  have hr10031 : R.eq 18 27 = false → R.eq 18 25 = false → R.eq 18 14 = false → R.eq 27 25 = false → R.eq 27 14 = false → R.eq 25 14 = false → False := hr4_of hnorain 3 6 7 4 5 rfl
  have hr10035 : R.eq 27 26 = false → R.eq 27 12 = false → R.eq 27 8 = false → R.eq 26 12 = false → R.eq 26 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 6 7 5 2 4 rfl
  have hr10042 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 5 2 4 3 1 rfl
  have hr10045 : R.eq 18 17 = false → R.eq 18 8 = false → R.eq 18 14 = false → R.eq 17 8 = false → R.eq 17 14 = false → R.eq 8 14 = false → False := hr4_of hnorain 3 6 2 4 5 rfl
  have hr10047 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 18 = false → R.eq 8 9 = false → R.eq 8 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 5 2 4 3 6 rfl
  have hr10060 : R.eq 20 19 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 6 4 1 0 rfl
  have hr10080 : R.eq 25 14 = false → R.eq 25 12 = false → R.eq 25 1 = false → R.eq 14 12 = false → R.eq 14 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 7 4 5 2 0 rfl
  have hr9956 : R.eq 8 14 = false → R.eq 8 13 = false → R.eq 8 18 = false → R.eq 14 13 = false → R.eq 14 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 2 4 5 3 6 rfl
  have hr9847 : R.eq 20 27 = false → R.eq 20 23 = false → R.eq 20 8 = false → R.eq 27 23 = false → R.eq 27 8 = false → R.eq 23 8 = false → False := hr4_of hnorain 5 6 7 2 4 rfl
  have hr9832 : R.eq 27 25 = false → R.eq 27 14 = false → R.eq 27 12 = false → R.eq 25 14 = false → R.eq 25 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 6 7 4 5 2 rfl
  have hr9936 : R.eq 8 14 = false → R.eq 8 20 = false → R.eq 8 27 = false → R.eq 14 20 = false → R.eq 14 27 = false → R.eq 20 27 = false → False := hr4_of hnorain 2 4 5 6 7 rfl
  have hr9851 : R.eq 27 23 = false → R.eq 27 8 = false → R.eq 27 14 = false → R.eq 23 8 = false → R.eq 23 14 = false → R.eq 8 14 = false → False := hr4_of hnorain 6 7 2 4 5 rfl
  have hr9899 : R.eq 20 27 = false → R.eq 20 23 = false → R.eq 20 2 = false → R.eq 27 23 = false → R.eq 27 2 = false → R.eq 23 2 = false → False := hr4_of hnorain 5 6 7 2 1 rfl
  have c10110 : R.eq 2 14 = false → R.eq 2 25 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9916; let u2 := hm9974; hr9922 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10114 : R.eq 10 18 = false → R.eq 10 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9856; let u2 := hm9893; hr9928 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10115 : R.eq 7 17 = false → R.eq 7 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9964; let u2 := hm10029; hr9931 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10124 : R.eq 8 10 = false → R.eq 10 23 = false → R.eq 14 23 = false → False := fun a0 a1 a2 => let u0 := hm9893; let u1 := hm9933; let u2 := hm10046; hr9946 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u0)
  have c10130 : R.eq 0 9 = false → R.eq 0 25 = false → R.eq 4 25 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9926; let u2 := hm10066; hr9958 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10160 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9949; let u2 := hm9981; hr10007 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10169 : R.eq 5 14 = false → R.eq 5 25 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm9916; let u1 := hm9998; let u2 := hm10022; hr10019 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10171 : R.eq 0 12 = false → R.eq 0 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9974; let u2 := hm10014; hr10023 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10178 : R.eq 14 18 = false → R.eq 18 25 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9916; let u1 := hm9988; let u2 := hm10064; hr10031 u2 a1 (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c10182 : R.eq 8 26 = false → R.eq 8 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9866; let u1 := hm9990; let u2 := hm10018; hr10035 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10187 : R.eq 4 8 = false → R.eq 4 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9926; let u2 := hm10018; hr10042 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c10190 : R.eq 8 18 = false → R.eq 14 17 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm10029; let u2 := hm10046; hr10045 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10191 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9861; let u2 := hm10018; hr10047 (R.symmF u2) (R.symmF a1) a2 u0 a0 u1
  have c10200 : R.eq 0 19 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm9901; let u1 := hm9949; let u2 := hm9992; hr10060 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10215 : R.eq 1 14 = false → R.eq 1 25 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9916; let u2 := hm9961; hr10080 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10219 : R.eq 14 27 = true → False := fun a0 => let u0 := hm9853; let u1 := hm9886; let u2 := hm9895; let u3 := hm9933; let u4 := hm9944; let u5 := hm9949; let u6 := hm9967; let u7 := hm9998; let u8 := hm10020; let u9 := hm10038; let u10 := hm10046; let u11 := hm10064; let u12 := R.transF2 (R.symm 14 27 a0) (R.symmF u11); let u13 := R.transF2 (R.symm 14 27 a0) (R.symmF u4); let u14 := R.transF1 (R.symm 14 27 a0) u0; let u15 := R.transF1 (R.symm 14 27 a0) u10; let u16 := of_f (fun u_h => c10182 u_h u15 u14); let u17 := R.transF2 (R.symm 8 26 u16) (R.symmF u1); let u18 := R.transF2 (R.symm 8 26 u16) (R.symmF u9); let u19 := R.transF2 (R.symm 8 26 u16) (R.symmF u2); let u20 := r4_2 hr9956 u10 u19 (R.symmF u7) u12 u8; let u21 := r4_1 hr9847 u6 (R.symmF u17) (R.symmF u4) (R.symmF u15) (R.symmF u3); let u22 := of_f (fun u_h => c10124 u18 u_h u13); let u23 := R.transF1 (R.symm 8 18 u20) (R.symmF u18); let u24 := R.transF1 (R.symm 20 23 u21) u5; let u25 := R.transF2 (R.symm 10 23 u22) (R.symmF u24); c10114 u23 u25 u12
  have c10220 : R.eq 14 18 = true → R.eq 9 12 = false → False := fun a0 a1 => let u0 := hm9853; let u1 := hm10046; let u2 := R.transF1 (R.symm 14 18 a0) u0; let u3 := R.transF1 (R.symm 14 18 a0) u1; c10191 u3 a1 u2
  have c10221 : R.eq 12 25 = true → False := fun a0 => let u0 := hm9850; let u1 := hm9871; let u2 := hm9964; let u3 := hm9992; let u4 := hm9998; let u5 := hm10009; let u6 := hm10018; let u7 := hm10020; let u8 := hm10029; let u9 := hm10046; let u10 := hm10048; let u11 := hm10064; let u12 := hm10066; let u13 := of_t (fun u_h => c10219 u_h); let u14 := R.transF1 a0 u12; let u15 := R.transF1 (R.symm 12 25 a0) u6; let u16 := of_t (fun u_h => c10220 u_h u14); let u17 := of_f (fun u_h => c10178 u16 u_h u13); let u18 := R.transF1 u17 u10; let u19 := R.transF1 u17 u15; let u20 := of_f (fun u_h => c10115 u_h u18 u19); let u21 := r4_1 hr9956 u9 u19 (R.symmF u4) u16 u7; let u22 := of_f (fun u_h => c10190 u19 u_h u16); let u23 := R.transF1 (R.symm 7 17 u20) u3; let u24 := R.transF1 u21 u5; let u25 := R.transF1 u22 u23; let u26 := R.transF1 u22 u1; let u27 := of_f (fun u_h => c10187 u24 u_h u14); let u28 := of_f (fun u_h => c10171 u_h u25 u26); R.transC u28 (R.symm 4 12 u27) u0
  exact let u0 := hm9830; let u1 := hm9835; let u2 := hm9853; let u3 := hm9916; let u4 := hm9933; let u5 := hm9938; let u6 := hm9944; let u7 := hm9955; let u8 := hm9964; let u9 := hm9967; let u10 := hm9974; let u11 := hm9981; let u12 := hm9982; let u13 := hm9988; let u14 := hm10009; let u15 := hm10014; let u16 := hm10018; let u17 := hm10022; let u18 := hm10046; let u19 := hm10050; let u20 := hm10061; let u21 := hm10066; let u22 := of_t (fun u_h => c10219 u_h); let u23 := of_t (fun u_h => c10221 u_h); let u24 := R.symm 27 12 (r4_2 hr9832 (R.symmF u13) (R.symmF u22) (R.symmF u3) (R.symmF u23) (R.symmF u2)); let u25 := R.transF1 (R.symm 12 27 u24) u10; let u26 := R.transF1 (R.symm 12 27 u24) u16; let u27 := r4_1 hr9936 u18 u26 u20 u22 u9; let u28 := R.symm 23 14 (r4_4 hr9851 (R.symmF u6) (R.symmF u26) (R.symmF u22) (R.symmF u4) u18); let u29 := R.transF1 (R.symm 8 20 u27) (R.symmF u1); let u30 := R.transF2 u27 u4; let u31 := R.transF1 (R.symm 8 20 u27) u8; let u32 := R.transF1 (R.symm 8 20 u27) u12; let u33 := R.transF1 u28 u5; let u34 := R.transF1 u28 u7; let u35 := R.symm 20 2 (r4_2 hr9899 u9 u30 (R.symmF u6) (R.symmF u25) (R.symmF u7)); let u36 := of_f (fun u_h => c10160 u_h u32 u29); let u37 := of_f (fun u_h => c10215 u33 u_h u23); let u38 := of_f (fun u_h => c10110 u34 u_h u23); let u39 := R.transF1 (R.symm 2 20 u35) u15; let u40 := R.transF2 (R.symm 5 19 u36) (R.symmF u0); let u41 := R.transF1 (R.symm 1 25 u37) (R.symmF u19); let u42 := R.transF1 (R.symm 2 25 u38) u15; let u43 := of_f (fun u_h => c10200 u_h u39 u31); let u44 := of_f (fun u_h => c10169 u40 u41 u_h); let u45 := R.transF2 (R.symm 0 19 u43) (R.symmF u11); let u46 := R.transF1 (R.symm 13 25 u44) u14; c10130 u45 u42 u46

theorem bad24_178 : ¬ PathGood 2 4 (codeToTourney 8 143933440) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 143933440 c
  have hm9830 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9858 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm10090 : R.eq 12 23 = false := hm2_of hnomono 5 2 7 rfl
  have hm9860 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm9914 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm10046 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm9867 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm9991 : R.eq 17 23 = false := hm2_of hnomono 6 2 7 rfl
  have hm10054 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm9954 : R.eq 8 23 = false := hm2_of hnomono 4 2 7 rfl
  have hm10075 : R.eq 23 26 = false := hm2_of hnomono 2 7 5 rfl
  have hm9903 : R.eq 20 26 = false := R.symmF (hm2_of hnomono 7 5 6 rfl)
  have hm9967 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm10071 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10099 : R.eq 23 25 = false := hm2_of hnomono 2 7 4 rfl
  have hm9880 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9974 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm10009 : R.eq 25 27 = false := R.symmF (hm2_of hnomono 6 7 4 rfl)
  have hm10092 : R.eq 18 27 = false := hm2_of hnomono 3 6 7 rfl
  have hm9901 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm9854 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm10032 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10096 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9996 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9990 : R.eq 20 27 = false := hm2_of hnomono 5 6 7 rfl
  have hm9937 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm10088 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm10011 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10023 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm9874 : R.eq 26 27 = false := R.symmF (hm2_of hnomono 6 7 5 rfl)
  have hm9881 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9920 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9948 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm10005 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10015 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10038 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hr9859 : R.eq 19 14 = false → R.eq 19 12 = false → R.eq 19 23 = false → R.eq 14 12 = false → R.eq 14 23 = false → R.eq 12 23 = false → False := hr4_of hnorain 6 4 5 2 7 rfl
  have hr9876 : R.eq 26 13 = false → R.eq 26 18 = false → R.eq 26 19 = false → R.eq 13 18 = false → R.eq 13 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 7 5 3 6 4 rfl
  have hr9921 : R.eq 9 18 = false → R.eq 9 17 = false → R.eq 9 23 = false → R.eq 18 17 = false → R.eq 18 23 = false → R.eq 17 23 = false → False := hr4_of hnorain 4 3 6 2 7 rfl
  have hr9925 : R.eq 8 23 = false → R.eq 8 26 = false → R.eq 8 13 = false → R.eq 23 26 = false → R.eq 23 13 = false → R.eq 26 13 = false → False := hr4_of hnorain 4 2 7 5 3 rfl
  have hr9960 : R.eq 23 26 = false → R.eq 23 20 = false → R.eq 23 19 = false → R.eq 26 20 = false → R.eq 26 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 2 7 5 6 4 rfl
  have hr10002 : R.eq 17 23 = false → R.eq 17 25 = false → R.eq 17 7 = false → R.eq 23 25 = false → R.eq 23 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 6 2 7 4 1 rfl
  have hr10004 : R.eq 20 19 = false → R.eq 20 8 = false → R.eq 20 23 = false → R.eq 19 8 = false → R.eq 19 23 = false → R.eq 8 23 = false → False := hr4_of hnorain 5 6 4 2 7 rfl
  have hr10006 : R.eq 19 8 = false → R.eq 19 23 = false → R.eq 19 26 = false → R.eq 8 23 = false → R.eq 8 26 = false → R.eq 23 26 = false → False := hr4_of hnorain 6 4 2 7 5 rfl
  have hr10014 : R.eq 18 27 = false → R.eq 18 25 = false → R.eq 18 8 = false → R.eq 27 25 = false → R.eq 27 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 3 6 7 4 2 rfl
  have hr10027 : R.eq 20 17 = false → R.eq 20 23 = false → R.eq 20 25 = false → R.eq 17 23 = false → R.eq 17 25 = false → R.eq 23 25 = false → False := hr4_of hnorain 5 6 2 7 4 rfl
  have hr10033 : R.eq 26 13 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 5 3 1 0 rfl
  have hr10040 : R.eq 23 25 = false → R.eq 23 9 = false → R.eq 23 18 = false → R.eq 25 9 = false → R.eq 25 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 2 7 4 3 6 rfl
  have hr10070 : R.eq 23 26 = false → R.eq 23 13 = false → R.eq 23 18 = false → R.eq 26 13 = false → R.eq 26 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 2 7 5 3 6 rfl
  have hr10080 : R.eq 19 14 = false → R.eq 19 12 = false → R.eq 19 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 4 5 2 1 rfl
  have hr10093 : R.eq 20 27 = false → R.eq 20 25 = false → R.eq 20 8 = false → R.eq 27 25 = false → R.eq 27 8 = false → R.eq 25 8 = false → False := hr4_of hnorain 5 6 7 4 2 rfl
  have hr9869 : R.eq 14 20 = false → R.eq 14 17 = false → R.eq 14 23 = false → R.eq 20 17 = false → R.eq 20 23 = false → R.eq 17 23 = false → False := hr4_of hnorain 4 5 6 2 7 rfl
  have hr9904 : R.eq 26 13 = false → R.eq 26 18 = false → R.eq 26 17 = false → R.eq 13 18 = false → R.eq 13 17 = false → R.eq 18 17 = false → False := hr4_of hnorain 7 5 3 6 2 rfl
  have c10110 : R.eq 12 19 = false → R.eq 14 23 = false → R.eq 19 23 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9858; let u2 := hm10090; hr9859 (R.symmF u0) (R.symmF a0) a2 (R.symmF u1) a1 u2
  have c10112 : R.eq 13 19 = false → R.eq 18 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9914; let u2 := hm10046; hr9876 (R.symmF u1) (R.symmF a1) (R.symmF a2) u2 a0 u0
  have c10130 : R.eq 9 17 = false → R.eq 9 23 = false → R.eq 18 23 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9991; let u2 := hm10054; hr9921 u0 a0 a1 (R.symmF u2) a2 u1
  have c10134 : R.eq 8 13 = false → R.eq 8 26 = false → R.eq 13 23 = false → False := fun a0 a1 a2 => let u0 := hm9914; let u1 := hm9954; let u2 := hm10075; hr9925 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c10153 : R.eq 19 23 = false → R.eq 20 23 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9903; let u1 := hm9967; let u2 := hm10075; hr9960 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c10178 : R.eq 7 17 = false → R.eq 7 23 = false → R.eq 17 25 = false → False := fun a0 a1 a2 => let u0 := hm9991; let u1 := hm10071; let u2 := hm10099; hr10002 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c10179 : R.eq 8 20 = false → R.eq 19 23 = false → R.eq 20 23 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm9954; let u2 := hm9967; hr10004 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c10180 : R.eq 8 26 = false → R.eq 19 23 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm9954; let u2 := hm10075; hr10006 (R.symmF u0) a1 a2 u1 a0 u2
  have c10184 : R.eq 8 18 = false → R.eq 8 27 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9974; let u1 := hm10009; let u2 := hm10092; hr10014 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c10191 : R.eq 17 25 = false → R.eq 20 23 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9901; let u1 := hm9991; let u2 := hm10099; hr10027 (R.symmF u0) a1 a2 u1 a0 u2
  have c10195 : R.eq 0 13 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9914; let u2 := hm10032; hr10033 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10201 : R.eq 9 23 = false → R.eq 18 23 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm10096; let u2 := hm10099; hr10040 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c10226 : R.eq 13 23 = false → R.eq 18 23 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9914; let u1 := hm10046; let u2 := hm10075; hr10070 u2 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u1
  have c10230 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9858; let u2 := hm9996; hr10080 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10239 : R.eq 8 20 = false → R.eq 8 27 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9974; let u1 := hm9990; let u2 := hm10009; hr10093 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10252 : R.eq 19 26 = false → R.eq 25 26 = true → False := fun a0 a1 => let u0 := hm9830; let u1 := hm9901; let u2 := hm9903; let u3 := hm9937; let u4 := hm9967; let u5 := hm9974; let u6 := hm9991; let u7 := hm10075; let u8 := hm10088; let u9 := hm10099; let u10 := R.transF1 a1 u2; let u11 := R.transF1 (R.symm 25 26 a1) u5; let u12 := of_f (fun u_h => c10180 u11 u_h a0); let u13 := R.transF1 (R.symm 19 23 u12) (R.symmF u4); let u14 := R.transF1 (R.symm 19 23 u12) u0; let u15 := r4_1 hr9869 u8 u14 (R.symmF u1) u13 u6; let u16 := R.transF2 u15 u3; c10191 u16 u13 u10
  have c10253 : R.eq 25 26 = true → False := fun a0 => let u0 := hm9860; let u1 := hm9880; let u2 := hm9954; let u3 := hm9990; let u4 := hm10011; let u5 := hm10023; let u6 := hm10046; let u7 := hm10075; let u8 := hm10088; let u9 := hm10090; let u10 := hm10092; let u11 := hm10099; let u12 := of_f (fun u_h => c10252 u_h a0); let u13 := R.transF1 (R.symm 19 26 u12) u0; let u14 := R.transF2 (R.symm 19 26 u12) (R.symmF u7); let u15 := R.transF1 u12 u4; let u16 := R.transF1 (R.symm 19 26 u12) u1; let u17 := of_f (fun u_h => c10110 u15 u_h u14); let u18 := R.transF1 (R.symm 14 23 u17) (R.symmF u8); let u19 := R.transF1 (R.symm 14 23 u17) u5; let u20 := of_f (fun u_h => c10179 u_h u14 u18); let u21 := of_f (fun u_h => c10134 u_h u16 u19); let u22 := of_f (fun u_h => c10226 u19 u_h u13); let u23 := R.transF2 (R.symm 8 20 u20) u3; let u24 := R.transF2 (R.symm 8 13 u21) u6; let u25 := R.transF2 (R.symm 18 23 u22) u11; c10184 u24 u23 u25
  have c10254 : R.eq 19 26 = true → False := fun a0 => let u0 := hm9860; let u1 := hm9880; let u2 := hm9954; let u3 := hm9990; let u4 := hm10011; let u5 := hm10023; let u6 := hm10046; let u7 := hm10075; let u8 := hm10088; let u9 := hm10090; let u10 := hm10092; let u11 := hm10099; let u12 := R.transF1 (R.symm 19 26 a0) u0; let u13 := R.transF2 (R.symm 19 26 a0) (R.symmF u7); let u14 := R.transF1 a0 u4; let u15 := R.transF1 (R.symm 19 26 a0) u1; let u16 := of_f (fun u_h => c10110 u14 u_h u13); let u17 := R.transF1 (R.symm 14 23 u16) (R.symmF u8); let u18 := R.transF1 (R.symm 14 23 u16) u5; let u19 := of_f (fun u_h => c10179 u_h u13 u17); let u20 := of_f (fun u_h => c10134 u_h u15 u18); let u21 := of_f (fun u_h => c10226 u18 u_h u12); let u22 := R.transF2 (R.symm 8 20 u19) u3; let u23 := R.transF2 (R.symm 8 13 u20) u6; let u24 := R.transF2 (R.symm 18 23 u21) u11; c10184 u23 u22 u24
  have c10255 : R.eq 19 23 = false → False := fun a0 => let u0 := hm9874; let u1 := hm9954; let u2 := hm9967; let u3 := hm10075; let u4 := hm10099; let u5 := of_t (fun u_h => c10254 u_h); let u6 := of_f (fun u_h => c10153 a0 u_h u5); let u7 := of_f (fun u_h => c10180 u_h a0 u5); let u8 := R.transF2 (R.symm 20 23 u6) u4; let u9 := R.transF1 u6 u1; let u10 := R.transF2 (R.symm 8 26 u7) u0; c10239 u9 u10 u8
  exact let u0 := hm9830; let u1 := hm9860; let u2 := hm9881; let u3 := hm9901; let u4 := hm9914; let u5 := hm9920; let u6 := hm9937; let u7 := hm9948; let u8 := hm9967; let u9 := hm9991; let u10 := hm10005; let u11 := hm10015; let u12 := hm10023; let u13 := hm10038; let u14 := hm10046; let u15 := hm10054; let u16 := hm10071; let u17 := hm10088; let u18 := hm10090; let u19 := hm10096; let u20 := hm10099; let u21 := of_t (fun u_h => c10253 u_h); let u22 := of_t (fun u_h => c10254 u_h); let u23 := of_f (fun u_h => c10255 u_h); let u24 := R.transF1 (R.symm 19 23 u23) (R.symmF u8); let u25 := R.transF1 (R.symm 19 23 u23) u0; let u26 := R.transF1 (R.symm 19 23 u23) u1; let u27 := R.transF1 (R.symm 19 23 u23) u10; let u28 := R.transF1 (R.symm 19 23 u23) u5; let u29 := R.transF1 u23 u18; let u30 := r4_1 hr9869 u17 u25 (R.symmF u3) u24 u9; let u31 := of_f (fun u_h => c10201 u27 u26 u_h); let u32 := of_f (fun u_h => c10130 u_h u27 u26); let u33 := R.transF2 u30 u6; let u34 := R.transF1 (R.symm 14 17 u30) u12; let u35 := R.transF1 u30 u2; let u36 := R.transF2 (R.symm 18 25 u31) u21; let u37 := R.transF1 (R.symm 9 17 u32) u7; let u38 := of_f (fun u_h => c10178 u_h u28 u33); let u39 := R.symm 26 17 (r4_2 hr9904 (R.symmF u4) (R.symmF u36) u14 u34 (R.symmF u15)); let u40 := of_f (fun u_h => c10230 u35 u_h u29); let u41 := of_f (fun u_h => c10112 u_h u36 u22); let u42 := R.transF1 (R.symm 7 17 u38) u11; let u43 := R.transF1 (R.symm 17 26 u39) u42; let u44 := R.transF1 (R.symm 17 26 u39) u37; let u45 := R.transF1 (R.symm 2 19 u40) u13; let u46 := R.transF1 u41 u45; c10195 u46 u43 u44

theorem bad24_179 : ¬ PathGood 2 4 (codeToTourney 8 143933696) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 143933696 c
  have hm9887 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm10008 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10088 : R.eq 5 23 = false := hm2_of hnomono 3 2 7 rfl
  have hm9831 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm9860 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm9881 : R.eq 18 24 = false := R.symmF (hm2_of hnomono 7 3 6 rfl)
  have hm10032 : R.eq 23 24 = false := hm2_of hnomono 2 7 3 rfl
  have hm10106 : R.eq 12 23 = false := hm2_of hnomono 5 2 7 rfl
  have hm9901 : R.eq 20 26 = false := R.symmF (hm2_of hnomono 7 5 6 rfl)
  have hm9919 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9971 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm9862 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm9987 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm10064 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm10089 : R.eq 21 23 = false := R.symmF (hm2_of hnomono 2 7 0 rfl)
  have hm10090 : R.eq 23 26 = false := hm2_of hnomono 2 7 5 rfl
  have hm9874 : R.eq 26 27 = false := R.symmF (hm2_of hnomono 6 7 5 rfl)
  have hm10017 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10052 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9841 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hm10015 : R.eq 25 27 = false := R.symmF (hm2_of hnomono 6 7 4 rfl)
  have hm10108 : R.eq 18 27 = false := hm2_of hnomono 3 6 7 rfl
  have hm9993 : R.eq 17 23 = false := hm2_of hnomono 6 2 7 rfl
  have hm9960 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9857 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm9999 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10045 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9936 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm10082 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm9913 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm10054 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm9837 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9867 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm9885 : R.eq 21 27 = false := R.symmF (hm2_of hnomono 6 7 0 rfl)
  have hm9992 : R.eq 20 27 = false := hm2_of hnomono 5 6 7 rfl
  have hm10104 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm9953 : R.eq 24 27 = false := R.symmF (hm2_of hnomono 6 7 3 rfl)
  have hm10009 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm10111 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm10115 : R.eq 23 25 = false := hm2_of hnomono 2 7 4 rfl
  have hm10027 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm10030 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm10086 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10034 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm9855 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9880 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10014 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm10019 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10038 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hr9895 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 23 = false → R.eq 9 5 = false → R.eq 9 23 = false → R.eq 5 23 = false → False := hr4_of hnorain 6 4 3 2 7 rfl
  have hr9914 : R.eq 24 18 = false → R.eq 24 19 = false → R.eq 24 14 = false → R.eq 18 19 = false → R.eq 18 14 = false → R.eq 19 14 = false → False := hr4_of hnorain 7 3 6 4 5 rfl
  have hr9915 : R.eq 12 23 = false → R.eq 12 24 = false → R.eq 12 18 = false → R.eq 23 24 = false → R.eq 23 18 = false → R.eq 24 18 = false → False := hr4_of hnorain 5 2 7 3 6 rfl
  have hr9946 : R.eq 26 20 = false → R.eq 26 19 = false → R.eq 26 7 = false → R.eq 20 19 = false → R.eq 20 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 7 5 6 4 1 rfl
  have hr9954 : R.eq 18 17 = false → R.eq 18 8 = false → R.eq 18 7 = false → R.eq 17 8 = false → R.eq 17 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 3 6 2 4 1 rfl
  have hr9961 : R.eq 9 5 = false → R.eq 9 23 = false → R.eq 9 21 = false → R.eq 5 23 = false → R.eq 5 21 = false → R.eq 23 21 = false → False := hr4_of hnorain 4 3 2 7 0 rfl
  have hr9963 : R.eq 23 26 = false → R.eq 23 20 = false → R.eq 23 19 = false → R.eq 26 20 = false → R.eq 26 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 2 7 5 6 4 rfl
  have hr9965 : R.eq 27 26 = false → R.eq 27 12 = false → R.eq 27 8 = false → R.eq 26 12 = false → R.eq 26 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 6 7 5 2 4 rfl
  have hr9968 : R.eq 18 27 = false → R.eq 18 25 = false → R.eq 18 6 = false → R.eq 27 25 = false → R.eq 27 6 = false → R.eq 25 6 = false → False := hr4_of hnorain 3 6 7 4 0 rfl
  have hr10026 : R.eq 18 17 = false → R.eq 18 23 = false → R.eq 18 26 = false → R.eq 17 23 = false → R.eq 17 26 = false → R.eq 23 26 = false → False := hr4_of hnorain 3 6 2 7 5 rfl
  have hr10050 : R.eq 26 20 = false → R.eq 26 19 = false → R.eq 26 6 = false → R.eq 20 19 = false → R.eq 20 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 7 5 6 4 0 rfl
  have hr10058 : R.eq 14 12 = false → R.eq 14 2 = false → R.eq 14 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 5 2 1 0 rfl
  have hr10066 : R.eq 18 27 = false → R.eq 18 25 = false → R.eq 18 14 = false → R.eq 27 25 = false → R.eq 27 14 = false → R.eq 25 14 = false → False := hr4_of hnorain 3 6 7 4 5 rfl
  have hr10080 : R.eq 18 17 = false → R.eq 18 8 = false → R.eq 18 14 = false → R.eq 17 8 = false → R.eq 17 14 = false → R.eq 8 14 = false → False := hr4_of hnorain 3 6 2 4 5 rfl
  have hr10084 : R.eq 23 26 = false → R.eq 23 13 = false → R.eq 23 18 = false → R.eq 26 13 = false → R.eq 26 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 2 7 5 3 6 rfl
  have hr10085 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 18 = false → R.eq 8 9 = false → R.eq 8 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 5 2 4 3 6 rfl
  have hr10094 : R.eq 14 20 = false → R.eq 14 27 = false → R.eq 14 21 = false → R.eq 20 27 = false → R.eq 20 21 = false → R.eq 27 21 = false → False := hr4_of hnorain 4 5 6 7 0 rfl
  have hr9834 : R.eq 27 25 = false → R.eq 27 14 = false → R.eq 27 12 = false → R.eq 25 14 = false → R.eq 25 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 6 7 4 5 2 rfl
  have hr9958 : R.eq 8 14 = false → R.eq 8 20 = false → R.eq 8 27 = false → R.eq 14 20 = false → R.eq 14 27 = false → R.eq 20 27 = false → False := hr4_of hnorain 2 4 5 6 7 rfl
  have hr10003 : R.eq 12 23 = false → R.eq 12 25 = false → R.eq 12 9 = false → R.eq 23 25 = false → R.eq 23 9 = false → R.eq 25 9 = false → False := hr4_of hnorain 5 2 7 4 3 rfl
  have hr9980 : R.eq 8 14 = false → R.eq 8 13 = false → R.eq 8 18 = false → R.eq 14 13 = false → R.eq 14 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 2 4 5 3 6 rfl
  have hr9846 : R.eq 24 5 = false → R.eq 24 8 = false → R.eq 24 7 = false → R.eq 5 8 = false → R.eq 5 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 7 3 2 4 1 rfl
  have hr9943 : R.eq 12 23 = false → R.eq 12 24 = false → R.eq 12 4 = false → R.eq 23 24 = false → R.eq 23 4 = false → R.eq 24 4 = false → False := hr4_of hnorain 5 2 7 3 1 rfl
  have c10139 : R.eq 5 19 = false → R.eq 9 23 = false → R.eq 19 23 = false → False := fun a0 a1 a2 => let u0 := hm9887; let u1 := hm10008; let u2 := hm10088; hr9895 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c10149 : R.eq 14 18 = false → R.eq 14 24 = false → R.eq 19 24 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9860; let u2 := hm9881; hr9914 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10150 : R.eq 12 18 = false → R.eq 12 24 = false → R.eq 18 23 = false → False := fun a0 a1 a2 => let u0 := hm9881; let u1 := hm10032; let u2 := hm10106; hr9915 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c10170 : R.eq 7 20 = false → R.eq 7 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9901; let u1 := hm9919; let u2 := hm9971; hr9946 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10173 : R.eq 7 17 = false → R.eq 7 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9987; let u2 := hm10064; hr9954 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10178 : R.eq 5 21 = false → R.eq 9 21 = false → R.eq 9 23 = false → False := fun a0 a1 a2 => let u0 := hm9887; let u1 := hm10088; let u2 := hm10089; hr9961 (R.symmF u0) a2 a1 u1 a0 (R.symmF u2)
  have c10180 : R.eq 19 23 = false → R.eq 20 23 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9901; let u1 := hm9971; let u2 := hm10090; hr9963 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c10182 : R.eq 8 26 = false → R.eq 8 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9874; let u1 := hm10017; let u2 := hm10052; hr9965 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10185 : R.eq 6 18 = false → R.eq 6 27 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9841; let u1 := hm10015; let u2 := hm10108; hr9968 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c10215 : R.eq 17 26 = false → R.eq 18 23 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9993; let u1 := hm10064; let u2 := hm10090; hr10026 (R.symmF u1) a1 a2 u0 a0 u2
  have c10232 : R.eq 6 20 = false → R.eq 6 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9901; let u1 := hm9960; let u2 := hm9971; hr10050 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10237 : R.eq 0 12 = false → R.eq 0 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9999; let u2 := hm10045; hr10058 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10244 : R.eq 14 18 = false → R.eq 18 25 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9936; let u1 := hm10015; let u2 := hm10108; hr10066 u2 a1 (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c10256 : R.eq 8 18 = false → R.eq 14 17 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm10064; let u2 := hm10082; hr10080 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10259 : R.eq 13 23 = false → R.eq 18 23 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm9913; let u1 := hm10054; let u2 := hm10090; hr10084 u2 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u1
  have c10260 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9867; let u2 := hm10052; hr10085 (R.symmF u2) (R.symmF a1) a2 u0 a0 u1
  have c10264 : R.eq 14 21 = false → R.eq 20 21 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9885; let u1 := hm9992; let u2 := hm10104; hr10094 u2 a2 a0 u1 a1 (R.symmF u0)
  have c10291 : R.eq 14 27 = false → R.eq 25 26 = true → False := fun a0 a1 => let u0 := hm9857; let u1 := hm9867; let u2 := hm9885; let u3 := hm9936; let u4 := hm9953; let u5 := hm9992; let u6 := hm10009; let u7 := hm10015; let u8 := hm10017; let u9 := hm10032; let u10 := hm10052; let u11 := hm10082; let u12 := hm10088; let u13 := hm10089; let u14 := hm10104; let u15 := hm10106; let u16 := hm10108; let u17 := hm10111; let u18 := hm10115; let u19 := R.transF1 a1 u8; let u20 := R.symm 27 12 (r4_2 hr9834 (R.symmF u7) (R.symmF a0) (R.symmF u3) (R.symmF u19) (R.symmF u0)); let u21 := R.transF2 (R.symm 12 27 u20) (R.symmF u4); let u22 := R.transF2 (R.symm 12 27 u20) (R.symmF u2); let u23 := R.transF2 (R.symm 12 27 u20) (R.symmF u16); let u24 := R.transF1 (R.symm 12 27 u20) u10; let u25 := of_f (fun u_h => c10150 u23 u21 u_h); let u26 := r4_1 hr9958 u11 u24 u14 a0 u5; let u27 := R.transF2 (R.symm 18 23 u25) u18; let u28 := R.transF2 (R.symm 18 23 u25) (R.symmF u13); let u29 := R.transF1 (R.symm 18 23 u25) u1; let u30 := R.transF1 (R.symm 8 20 u26) u6; let u31 := of_f (fun u_h => c10244 u_h u27 a0); let u32 := R.transF2 (R.symm 14 18 u31) u28; let u33 := R.symm 12 9 (r4_2 hr10003 u15 u19 u18 (R.symmF u29) (R.symmF u17)); let u34 := of_f (fun u_h => c10264 u32 u_h a0); let u35 := R.transF2 (R.symm 9 12 u33) u22; let u36 := R.transF1 (R.symm 20 21 u34) u30; c10178 u36 u35 u29
  have c10292 : R.eq 25 26 = true → False := fun a0 => let u0 := hm9857; let u1 := hm9860; let u2 := hm9862; let u3 := hm9867; let u4 := hm9881; let u5 := hm9913; let u6 := hm9919; let u7 := hm9953; let u8 := hm9971; let u9 := hm9987; let u10 := hm10008; let u11 := hm10009; let u12 := hm10017; let u13 := hm10027; let u14 := hm10030; let u15 := hm10032; let u16 := hm10052; let u17 := hm10054; let u18 := hm10064; let u19 := hm10082; let u20 := hm10086; let u21 := hm10088; let u22 := hm10090; let u23 := hm10108; let u24 := of_f (fun u_h => c10291 u_h a0); let u25 := R.transF2 (R.symm 14 27 u24) (R.symmF u7); let u26 := R.transF2 (R.symm 14 27 u24) (R.symmF u23); let u27 := R.transF1 (R.symm 14 27 u24) u0; let u28 := R.transF1 (R.symm 14 27 u24) u19; let u29 := of_f (fun u_h => c10149 u26 u25 u_h); let u30 := of_f (fun u_h => c10182 u_h u28 u27); let u31 := R.transF2 (R.symm 19 24 u29) (R.symmF u15); let u32 := R.transF1 u29 u14; let u33 := R.transF2 (R.symm 8 26 u30) (R.symmF u5); let u34 := R.transF1 (R.symm 8 26 u30) (R.symmF u2); let u35 := of_f (fun u_h => c10139 u32 u_h u31); let u36 := r4_2 hr9980 u19 u33 (R.symmF u13) u26 u17; let u37 := R.transF1 (R.symm 9 23 u35) (R.symmF u3); let u38 := of_f (fun u_h => c10215 u34 u37 u_h); let u39 := R.transF1 (R.symm 18 26 u38) (R.symmF u1); let u40 := R.transF1 (R.symm 25 26 a0) u20; let u41 := R.transF1 (R.symm 19 24 u29) u6; let u42 := R.transF2 (R.symm 8 18 u36) u4; let u43 := of_f (fun u_h => c10180 u31 u_h u39); let u44 := of_f (fun u_h => c10170 u_h u40 u39); let u45 := r4_4 hr9846 (R.symmF u14) (R.symmF u42) (R.symmF u41) u11 (R.symmF u9); let u46 := R.transF1 u43 u21; R.transC u45 u44 u46
  have c10293 : R.eq 14 27 = true → False := fun a0 => let u0 := hm9857; let u1 := hm9860; let u2 := hm9862; let u3 := hm9867; let u4 := hm9913; let u5 := hm9953; let u6 := hm9992; let u7 := hm10008; let u8 := hm10015; let u9 := hm10017; let u10 := hm10027; let u11 := hm10030; let u12 := hm10032; let u13 := hm10034; let u14 := hm10052; let u15 := hm10054; let u16 := hm10064; let u17 := hm10082; let u18 := hm10088; let u19 := hm10090; let u20 := hm10108; let u21 := of_t (fun u_h => c10292 u_h); let u22 := R.transF2 (R.symm 14 27 a0) (R.symmF u5); let u23 := R.transF2 (R.symm 14 27 a0) (R.symmF u20); let u24 := R.transF1 (R.symm 14 27 a0) u0; let u25 := R.transF1 (R.symm 14 27 a0) u17; let u26 := of_f (fun u_h => c10149 u23 u22 u_h); let u27 := of_f (fun u_h => c10182 u_h u25 u24); let u28 := R.transF2 (R.symm 19 24 u26) (R.symmF u12); let u29 := R.transF1 u26 u11; let u30 := R.transF2 (R.symm 8 26 u27) (R.symmF u21); let u31 := R.transF1 (R.symm 8 26 u27) u13; let u32 := R.transF2 (R.symm 8 26 u27) (R.symmF u4); let u33 := R.transF1 (R.symm 8 26 u27) (R.symmF u2); let u34 := of_f (fun u_h => c10139 u29 u_h u28); let u35 := R.transF1 (R.symm 9 23 u34) (R.symmF u3); let u36 := r4_2 hr9980 u17 u32 (R.symmF u10) u23 u15; let u37 := R.transF2 u36 u30; let u38 := of_f (fun u_h => c10215 u33 u35 u_h); let u39 := R.transF1 (R.symm 8 18 u36) u13; let u40 := R.transF1 (R.symm 18 26 u38) (R.symmF u1); let u41 := of_f (fun u_h => c10185 u39 u_h u37); let u42 := of_f (fun u_h => c10232 u_h u31 u40); R.transC (R.symm 6 20 u42) u41 u6
  have c10294 : R.eq 14 18 = true → R.eq 9 12 = false → False := fun a0 a1 => let u0 := hm9857; let u1 := hm10082; let u2 := R.transF1 (R.symm 14 18 a0) u0; let u3 := R.transF1 (R.symm 14 18 a0) u1; c10260 u3 a1 u2
  have c10295 : R.eq 12 25 = true → False := fun a0 => let u0 := hm9855; let u1 := hm9880; let u2 := hm9881; let u3 := hm9987; let u4 := hm10014; let u5 := hm10019; let u6 := hm10032; let u7 := hm10038; let u8 := hm10052; let u9 := hm10064; let u10 := hm10082; let u11 := hm10086; let u12 := hm10090; let u13 := hm10106; let u14 := hm10108; let u15 := hm10111; let u16 := hm10115; let u17 := of_t (fun u_h => c10292 u_h); let u18 := of_t (fun u_h => c10293 u_h); let u19 := R.transF1 a0 u15; let u20 := R.transF1 (R.symm 12 25 a0) u8; let u21 := of_t (fun u_h => c10294 u_h u19); let u22 := of_f (fun u_h => c10244 u21 u_h u18); let u23 := R.transF2 (R.symm 18 25 u22) (R.symmF u16); let u24 := R.transF2 (R.symm 18 25 u22) u17; let u25 := R.transF1 (R.symm 18 25 u22) (R.symmF u2); let u26 := R.transF1 u22 u11; let u27 := R.transF1 u22 u20; let u28 := of_f (fun u_h => c10259 u_h u23 u24); let u29 := R.transF2 (R.symm 12 25 a0) (R.symmF u25); let u30 := of_f (fun u_h => c10173 u_h u26 u27); let u31 := of_f (fun u_h => c10256 u27 u_h u21); let u32 := R.transF1 (R.symm 13 23 u28) u7; let u33 := R.transF1 (R.symm 7 17 u30) u5; let u34 := R.transF1 u31 u33; let u35 := R.transF1 u31 u1; let u36 := R.symm 12 4 (r4_2 hr9943 u13 u29 u6 (R.symmF u32) (R.symmF u4)); let u37 := of_f (fun u_h => c10237 u_h u34 u35); R.transC u37 (R.symm 4 12 u36) u0
  exact let u0 := hm9857; let u1 := hm9867; let u2 := hm9885; let u3 := hm9936; let u4 := hm9953; let u5 := hm9992; let u6 := hm10009; let u7 := hm10015; let u8 := hm10032; let u9 := hm10052; let u10 := hm10082; let u11 := hm10088; let u12 := hm10089; let u13 := hm10104; let u14 := hm10106; let u15 := hm10108; let u16 := hm10111; let u17 := hm10115; let u18 := of_t (fun u_h => c10293 u_h); let u19 := of_t (fun u_h => c10295 u_h); let u20 := R.symm 27 12 (r4_2 hr9834 (R.symmF u7) (R.symmF u18) (R.symmF u3) (R.symmF u19) (R.symmF u0)); let u21 := R.transF2 (R.symm 12 27 u20) (R.symmF u4); let u22 := R.transF2 (R.symm 12 27 u20) (R.symmF u2); let u23 := R.transF2 (R.symm 12 27 u20) (R.symmF u15); let u24 := R.transF1 (R.symm 12 27 u20) u9; let u25 := of_f (fun u_h => c10150 u23 u21 u_h); let u26 := r4_1 hr9958 u10 u24 u13 u18 u5; let u27 := R.transF2 (R.symm 18 23 u25) u17; let u28 := R.transF2 (R.symm 18 23 u25) (R.symmF u12); let u29 := R.transF1 (R.symm 18 23 u25) u1; let u30 := R.transF1 (R.symm 8 20 u26) u6; let u31 := of_f (fun u_h => c10244 u_h u27 u18); let u32 := R.symm 12 9 (r4_2 hr10003 u14 u19 u17 (R.symmF u29) (R.symmF u16)); let u33 := R.transF2 (R.symm 14 18 u31) u28; let u34 := R.transF2 (R.symm 9 12 u32) u22; let u35 := of_f (fun u_h => c10264 u33 u_h u18); let u36 := of_f (fun u_h => c10178 u_h u34 u29); R.transC u36 (R.symm 20 21 u35) u30

theorem bad24_180 : ¬ PathGood 2 4 (codeToTourney 8 135799040) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 135799040 c
  have hm9834 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9860 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm10036 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm9830 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm9884 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9918 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm9832 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm9865 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9980 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm9836 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9876 : R.eq 26 27 = false := R.symmF (hm2_of hnomono 6 7 5 rfl)
  have hm9904 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9889 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm10071 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9862 : R.eq 13 24 = false := R.symmF (hm2_of hnomono 7 3 5 rfl)
  have hm9869 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm10006 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm9857 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm9879 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm10031 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9854 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9927 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9838 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hm9964 : R.eq 20 27 = false := hm2_of hnomono 5 6 7 rfl
  have hm9987 : R.eq 25 27 = false := R.symmF (hm2_of hnomono 6 7 4 rfl)
  have hm9928 : R.eq 19 27 = false := hm2_of hnomono 4 6 7 rfl
  have hm9931 : R.eq 24 27 = false := R.symmF (hm2_of hnomono 6 7 3 rfl)
  have hm10072 : R.eq 13 20 = false := hm2_of hnomono 3 5 6 rfl
  have hm9846 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9883 : R.eq 8 19 = false := hm2_of hnomono 2 4 6 rfl
  have hm9900 : R.eq 20 26 = false := R.symmF (hm2_of hnomono 7 5 6 rfl)
  have hm9965 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm9971 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9995 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10022 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10030 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm10052 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm10076 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm10075 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9897 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm9966 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9986 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9988 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm10009 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm10016 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hr9872 : R.eq 17 8 = false → R.eq 17 9 = false → R.eq 17 13 = false → R.eq 8 9 = false → R.eq 8 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 6 2 4 3 5 rfl
  have hr9874 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 2 = false → R.eq 19 17 = false → R.eq 19 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 5 4 6 2 1 rfl
  have hr9885 : R.eq 20 18 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 5 6 3 2 4 rfl
  have hr9903 : R.eq 27 26 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 26 14 = false → R.eq 26 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 6 7 5 4 3 rfl
  have hr9913 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 4 3 2 1 rfl
  have hr9916 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 6 = false → R.eq 13 14 = false → R.eq 13 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 7 3 5 4 0 rfl
  have hr9922 : R.eq 25 19 = false → R.eq 25 18 = false → R.eq 25 13 = false → R.eq 19 18 = false → R.eq 19 13 = false → R.eq 18 13 = false → False := hr4_of hnorain 7 4 6 3 5 rfl
  have hr9924 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr9925 : R.eq 20 27 = false → R.eq 20 25 = false → R.eq 20 6 = false → R.eq 27 25 = false → R.eq 27 6 = false → R.eq 25 6 = false → False := hr4_of hnorain 5 6 7 4 0 rfl
  have hr9959 : R.eq 13 14 = false → R.eq 13 19 = false → R.eq 13 27 = false → R.eq 14 19 = false → R.eq 14 27 = false → R.eq 19 27 = false → False := hr4_of hnorain 3 5 4 6 7 rfl
  have hr9963 : R.eq 27 24 = false → R.eq 27 13 = false → R.eq 27 14 = false → R.eq 24 13 = false → R.eq 24 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 6 7 3 5 4 rfl
  have hr9970 : R.eq 26 14 = false → R.eq 26 19 = false → R.eq 26 17 = false → R.eq 14 19 = false → R.eq 14 17 = false → R.eq 19 17 = false → False := hr4_of hnorain 7 5 4 6 2 rfl
  have hr10010 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 13 14 = false → R.eq 13 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 6 3 5 4 0 rfl
  have hr10069 : R.eq 9 13 = false → R.eq 9 20 = false → R.eq 9 27 = false → R.eq 13 20 = false → R.eq 13 27 = false → R.eq 20 27 = false → False := hr4_of hnorain 4 3 5 6 7 rfl
  have hr10070 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 19 = false → R.eq 13 14 = false → R.eq 13 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 7 3 5 4 6 rfl
  have hr9843 : R.eq 13 20 = false → R.eq 13 27 = false → R.eq 13 25 = false → R.eq 20 27 = false → R.eq 20 25 = false → R.eq 27 25 = false → False := hr4_of hnorain 3 5 6 7 4 rfl
  have hr9847 : R.eq 20 27 = false → R.eq 20 25 = false → R.eq 20 7 = false → R.eq 27 25 = false → R.eq 27 7 = false → R.eq 25 7 = false → False := hr4_of hnorain 5 6 7 4 1 rfl
  have hr9856 : R.eq 13 12 = false → R.eq 13 8 = false → R.eq 13 19 = false → R.eq 12 8 = false → R.eq 12 19 = false → R.eq 8 19 = false → False := hr4_of hnorain 3 5 2 4 6 rfl
  have hr9961 : R.eq 9 13 = false → R.eq 9 20 = false → R.eq 9 16 = false → R.eq 13 20 = false → R.eq 13 16 = false → R.eq 20 16 = false → False := hr4_of hnorain 4 3 5 6 1 rfl
  have hr9994 : R.eq 25 9 = false → R.eq 25 13 = false → R.eq 25 20 = false → R.eq 9 13 = false → R.eq 9 20 = false → R.eq 13 20 = false → False := hr4_of hnorain 7 4 3 5 6 rfl
  have c10090 : R.eq 8 13 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9860; let u2 := hm10036; hr9872 (R.symmF u1) (R.symmF a1) (R.symmF a2) u0 a0 u2
  have c10091 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9884; let u2 := hm9918; hr9874 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10096 : R.eq 5 20 = false → R.eq 8 18 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9865; let u2 := hm9980; hr9885 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10108 : R.eq 9 26 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9876; let u2 := hm9904; hr9903 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10116 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9889; let u2 := hm10071; hr9913 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10119 : R.eq 6 13 = false → R.eq 6 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9869; let u2 := hm10006; hr9916 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u1)
  have c10122 : R.eq 13 19 = false → R.eq 13 25 = false → R.eq 18 25 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9879; let u2 := hm10031; hr9922 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10124 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9836; let u1 := hm9854; let u2 := hm9927; hr9924 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10125 : R.eq 6 20 = false → R.eq 6 27 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm9838; let u1 := hm9964; let u2 := hm9987; hr9925 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10149 : R.eq 13 19 = false → R.eq 13 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9928; let u2 := hm10006; hr9959 u2 a0 a1 u0 a2 u1
  have c10150 : R.eq 13 27 = false → R.eq 14 24 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9931; let u2 := hm10006; hr9963 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10153 : R.eq 14 17 = false → R.eq 17 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9904; let u2 := hm9918; hr9970 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c10181 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9869; let u1 := hm10006; let u2 := hm10031; hr10010 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10227 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9964; let u1 := hm10036; let u2 := hm10072; hr10069 u1 a0 a1 u2 a2 u0
  have c10228 : R.eq 13 19 = false → R.eq 14 24 = false → R.eq 19 24 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9862; let u2 := hm10006; hr10070 (R.symmF u1) (R.symmF a1) (R.symmF a2) u2 a0 u0
  have c10238 : R.eq 14 27 = true → R.eq 8 20 = false → R.eq 25 26 = true → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9836; let u2 := hm9838; let u3 := hm9846; let u4 := hm9860; let u5 := hm9869; let u6 := hm9879; let u7 := hm9883; let u8 := hm9884; let u9 := hm9889; let u10 := hm9900; let u11 := hm9918; let u12 := hm9927; let u13 := hm9964; let u14 := hm9965; let u15 := hm9971; let u16 := hm9980; let u17 := hm9987; let u18 := hm9995; let u19 := hm10006; let u20 := hm10022; let u21 := hm10030; let u22 := hm10031; let u23 := hm10052; let u24 := hm10072; let u25 := hm10076; let u26 := R.transF1 (R.symm 14 27 a0) u5; let u27 := R.transF1 (R.symm 14 27 a0) u19; let u28 := R.transF1 (R.symm 14 27 a0) u1; let u29 := R.transF1 a2 u10; let u30 := of_f (fun u_h => c10125 u_h u26 u29); let u31 := r4_2 hr9843 u24 u27 u13 u29 (R.symmF u17); let u32 := of_f (fun u_h => c10227 u_h u28 u27); let u33 := R.transF2 (R.symm 6 20 u30) (R.symmF u0); let u34 := R.transF1 u31 u2; let u35 := R.transF2 (R.symm 13 25 u31) (R.symmF u6); let u36 := R.transF1 (R.symm 9 20 u32) u9; let u37 := of_f (fun u_h => c10181 u34 u33 u_h); let u38 := of_f (fun u_h => c10096 u36 u_h a1); let u39 := R.transF2 (R.symm 8 18 u38) (R.symmF u22); let u40 := R.transF1 (R.symm 8 18 u38) (R.symmF u4); let u41 := R.transF2 (R.symm 14 18 u37) (R.symmF u40); let u42 := R.transF1 (R.symm 14 27 a0) u25; let u43 := R.symm 20 7 (r4_2 hr9847 u13 u29 (R.symmF u17) (R.symmF u42) (R.symmF u23)); let u44 := R.trans 6 20 7 u30 (R.symm 7 20 u43); let u45 := R.trans 6 20 9 u30 (R.symm 9 20 u32); let u46 := R.transF1 u37 u3; let u47 := r4_4 hr9856 (R.symmF u14) (R.symmF u39) u35 (R.symmF u21) u7; let u48 := R.transF1 u44 u18; let u49 := R.transF1 (R.symm 6 9 u45) u48; let u50 := of_f (fun u_h => c10124 u49 u_h u46); let u51 := R.transF1 (R.symm 0 14 u50) (R.symmF u20); let u52 := R.transF1 (R.symm 12 19 u47) u15; c10091 u51 u52 u41
  have c10240 : R.eq 14 27 = false → R.eq 25 26 = true → False := fun a0 a1 => let u0 := hm9879; let u1 := hm9900; let u2 := hm9904; let u3 := hm9964; let u4 := hm9987; let u5 := hm10006; let u6 := hm10036; let u7 := hm10072; let u8 := hm10075; let u9 := R.transF1 a1 u1; let u10 := R.transF1 (R.symm 25 26 a1) u8; let u11 := of_f (fun u_h => c10108 u10 u_h a0); let u12 := R.transF1 (R.symm 9 27 u11) (R.symmF u6); let u13 := of_f (fun u_h => c10149 u_h u12 a0); let u14 := r4_2 hr9843 u7 u12 u3 u9 (R.symmF u4); R.transC (R.symm 13 19 u13) u14 u0
  have c10241 : R.eq 25 26 = true → False := fun a0 => let u0 := hm9834; let u1 := hm9836; let u2 := hm10006; let u3 := hm10072; let u4 := of_f (fun u_h => c10240 u_h a0); let u5 := R.transF1 (R.symm 14 27 u4) u2; let u6 := R.transF1 (R.symm 14 27 u4) u1; let u7 := of_f (fun u_h => c10227 u_h u6 u5); let u8 := R.transF1 (R.symm 9 20 u7) u0; c10238 u4 u8 a0
  have c10242 : R.eq 14 27 = true → False := fun a0 => let u0 := hm9832; let u1 := hm9834; let u2 := hm9836; let u3 := hm9838; let u4 := hm9860; let u5 := hm9869; let u6 := hm9879; let u7 := hm9889; let u8 := hm9897; let u9 := hm9900; let u10 := hm9931; let u11 := hm9964; let u12 := hm9980; let u13 := hm9987; let u14 := hm10006; let u15 := hm10031; let u16 := hm10036; let u17 := hm10072; let u18 := hm10075; let u19 := of_t (fun u_h => c10241 u_h); let u20 := R.transF1 (R.symm 14 27 a0) u5; let u21 := R.transF2 (R.symm 14 27 a0) (R.symmF u10); let u22 := R.transF1 (R.symm 14 27 a0) u14; let u23 := R.transF1 (R.symm 14 27 a0) u2; let u24 := of_f (fun u_h => c10227 u_h u23 u22); let u25 := R.transF2 u24 u18; let u26 := r4_2 hr9843 u17 u22 u11 u25 (R.symmF u13); let u27 := R.transF2 (R.symm 13 25 u26) (R.symmF u6); let u28 := R.transF2 (R.symm 9 20 u24) (R.symmF u8); let u29 := R.transF1 (R.symm 9 20 u24) u1; let u30 := R.transF1 (R.symm 9 20 u24) u7; let u31 := of_f (fun u_h => c10125 u_h u20 u25); let u32 := R.transF2 (R.symm 13 25 u26) u19; let u33 := R.transF1 u26 u3; let u34 := of_f (fun u_h => c10228 u27 u21 u_h); let u35 := of_f (fun u_h => c10096 u30 u_h u29); let u36 := R.transF2 (R.symm 6 20 u31) u9; let u37 := R.transF2 (R.symm 6 20 u31) (R.symmF u0); let u38 := of_f (fun u_h => c10119 u33 u_h u21); let u39 := of_f (fun u_h => c10181 u33 u37 u_h); let u40 := R.transF2 (R.symm 8 18 u35) (R.symmF u15); let u41 := of_f (fun u_h => c10090 u40 u28 u_h); let u42 := R.transF1 (R.symm 8 18 u35) (R.symmF u4); let u43 := R.transF2 u38 u36; let u44 := R.transF2 (R.symm 14 18 u39) (R.symmF u42); let u45 := R.transF2 u41 u32; let u46 := R.transF2 (R.symm 19 24 u34) u43; c10153 u44 u45 u46
  have c10243 : R.eq 13 27 = false → False := fun a0 => let u0 := hm9879; let u1 := hm9883; let u2 := hm9884; let u3 := hm9918; let u4 := hm9927; let u5 := hm9964; let u6 := hm9966; let u7 := hm9986; let u8 := hm9987; let u9 := hm9988; let u10 := hm10006; let u11 := hm10009; let u12 := hm10016; let u13 := hm10022; let u14 := hm10036; let u15 := hm10071; let u16 := hm10072; let u17 := hm10075; let u18 := of_t (fun u_h => c10242 u_h); let u19 := of_f (fun u_h => c10150 a0 u_h u18); let u20 := of_f (fun u_h => c10149 u_h a0 u18); let u21 := R.transF1 u19 u11; let u22 := R.transF1 u19 u7; let u23 := R.transF2 (R.symm 13 19 u20) u0; let u24 := R.transF2 (R.symm 13 19 u20) (R.symmF u3); let u25 := R.transF2 (R.symm 13 19 u20) (R.symmF u12); let u26 := R.transF1 u20 u1; let u27 := r4_4 hr9843 u16 a0 u23 u5 (R.symmF u8); let u28 := of_f (fun u_h => c10090 u26 u_h u24); let u29 := R.transF1 u27 u17; let u30 := R.transF1 u28 u2; let u31 := r4_2 hr9961 u14 u29 u16 u25 (R.symmF u9); let u32 := of_f (fun u_h => c10116 u30 u_h u21); let u33 := R.transF1 u31 u6; let u34 := R.transF1 (R.symm 2 14 u32) u13; c10124 u33 u34 u22
  exact let u0 := hm9832; let u1 := hm9900; let u2 := hm9904; let u3 := hm9928; let u4 := hm9987; let u5 := hm10031; let u6 := hm10036; let u7 := hm10072; let u8 := hm10075; let u9 := of_t (fun u_h => c10242 u_h); let u10 := of_f (fun u_h => c10243 u_h); let u11 := R.transF2 (R.symm 13 27 u10) (R.symmF u4); let u12 := R.transF2 (R.symm 13 27 u10) (R.symmF u3); let u13 := R.transF1 (R.symm 13 27 u10) u6; let u14 := of_f (fun u_h => c10122 u12 u11 u_h); let u15 := of_f (fun u_h => c10108 u_h u13 u9); let u16 := R.transF1 (R.symm 18 25 u14) (R.symmF u0); let u17 := R.transF2 (R.symm 9 26 u15) (R.symmF u1); hr9994 (R.symmF u8) (R.symmF u11) (R.symmF u16) u6 u17 u7

theorem bad24_181 : ¬ PathGood 2 4 (codeToTourney 9 0) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 0 c
  have hm21424 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm21442 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21545 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm21441 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21520 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm21609 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm21446 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm21438 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm21629 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm21476 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm21533 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm21630 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm21447 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm21549 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm21627 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21535 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm21604 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm21528 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm21623 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21487 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm21491 : R.eq 24 35 = false := R.symmF (hm2_of hnomono 8 7 3 rfl)
  have hm21566 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21555 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm21548 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21553 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21601 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm21619 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm21607 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21482 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm21547 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm21532 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm21504 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm21544 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm21617 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm21499 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm21500 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm21584 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm21452 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm21569 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm21593 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm21488 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hr21459 : R.eq 35 25 = false → R.eq 35 9 = false → R.eq 35 4 = false → R.eq 25 9 = false → R.eq 25 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 8 7 4 3 1 rfl
  have hr21461 : R.eq 13 5 = false → R.eq 13 2 = false → R.eq 13 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 3 2 1 0 rfl
  have hr21468 : R.eq 35 25 = false → R.eq 35 9 = false → R.eq 35 5 = false → R.eq 25 9 = false → R.eq 25 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 8 7 4 3 2 rfl
  have hr21475 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have hr21501 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 1 = false → R.eq 18 5 = false → R.eq 18 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 7 6 3 2 0 rfl
  have hr21503 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr21510 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr21513 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 14 = false → R.eq 27 20 = false → R.eq 27 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 8 7 6 5 4 rfl
  have hr21550 : R.eq 35 24 = false → R.eq 35 4 = false → R.eq 35 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 8 7 3 1 0 rfl
  have hr21556 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 4 3 2 1 rfl
  have hr21561 : R.eq 9 5 = false → R.eq 9 2 = false → R.eq 9 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 3 2 1 0 rfl
  have hr21571 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr21585 : R.eq 35 26 = false → R.eq 35 11 = false → R.eq 35 0 = false → R.eq 26 11 = false → R.eq 26 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 8 7 5 1 0 rfl
  have hr21586 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have hr21592 : R.eq 35 25 = false → R.eq 35 7 = false → R.eq 35 0 = false → R.eq 25 7 = false → R.eq 25 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 8 7 4 1 0 rfl
  have hr21598 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr21616 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 5 4 1 0 rfl
  have hr21624 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 6 5 4 2 rfl
  have hr21626 : R.eq 35 25 = false → R.eq 35 8 = false → R.eq 35 2 = false → R.eq 25 8 = false → R.eq 25 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 8 7 4 2 1 rfl
  have hr21515 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr21429 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr21434 : R.eq 35 27 = false → R.eq 35 19 = false → R.eq 35 8 = false → R.eq 27 19 = false → R.eq 27 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 8 7 6 4 2 rfl
  have hr21489 : R.eq 35 26 = false → R.eq 35 13 = false → R.eq 35 4 = false → R.eq 26 13 = false → R.eq 26 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 8 7 5 3 1 rfl
  have hr21490 : R.eq 35 26 = false → R.eq 35 13 = false → R.eq 35 5 = false → R.eq 26 13 = false → R.eq 26 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 8 7 5 3 2 rfl
  have hr21541 : R.eq 35 26 = false → R.eq 35 12 = false → R.eq 35 2 = false → R.eq 26 12 = false → R.eq 26 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 8 7 5 2 1 rfl
  have c21637 : R.eq 4 25 = false → R.eq 4 35 = false → R.eq 9 35 = false → False := fun a0 a1 a2 => let u0 := hm21424; let u1 := hm21442; let u2 := hm21545; hr21459 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21639 : R.eq 0 5 = false → R.eq 0 13 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm21441; let u1 := hm21520; let u2 := hm21609; hr21461 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21643 : R.eq 5 25 = false → R.eq 5 35 = false → R.eq 9 35 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21446; let u2 := hm21545; hr21468 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21647 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm21438; let u1 := hm21520; let u2 := hm21629; hr21475 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21655 : R.eq 1 18 = false → R.eq 1 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm21476; let u1 := hm21533; let u2 := hm21630; hr21501 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21656 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm21447; let u1 := hm21549; let u2 := hm21627; hr21503 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21659 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm21447; let u1 := hm21535; let u2 := hm21604; hr21510 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21660 : R.eq 14 27 = false → R.eq 14 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21438; let u1 := hm21528; let u2 := hm21623; hr21513 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21678 : R.eq 0 24 = false → R.eq 0 35 = false → R.eq 4 35 = false → False := fun a0 a1 a2 => let u0 := hm21487; let u1 := hm21491; let u2 := hm21566; hr21550 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21681 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm21446; let u1 := hm21555; let u2 := hm21609; hr21556 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21686 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm21441; let u1 := hm21446; let u2 := hm21609; hr21561 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21691 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm21424; let u1 := hm21555; let u2 := hm21566; hr21571 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21699 : R.eq 0 26 = false → R.eq 0 35 = false → R.eq 11 35 = false → False := fun a0 a1 a2 => let u0 := hm21548; let u1 := hm21553; let u2 := hm21601; hr21585 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21700 : R.eq 0 18 = false → R.eq 0 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm21533; let u1 := hm21566; let u2 := hm21619; hr21586 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21703 : R.eq 0 25 = false → R.eq 0 35 = false → R.eq 7 35 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21607; let u2 := hm21627; hr21592 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21706 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm21438; let u1 := hm21528; let u2 := hm21555; hr21598 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21716 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm21482; let u1 := hm21528; let u2 := hm21627; hr21616 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21720 : R.eq 8 20 = false → R.eq 8 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm21438; let u1 := hm21528; let u2 := hm21547; hr21624 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21722 : R.eq 2 25 = false → R.eq 2 35 = false → R.eq 8 35 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21532; let u2 := hm21535; hr21626 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21726 : R.eq 9 27 = true → R.eq 0 1 = false → R.eq 0 27 = false → R.eq 1 27 = false → False := fun a0 a1 a2 a3 => let u0 := hm21424; let u1 := hm21533; let u2 := hm21545; let u3 := hm21619; let u4 := hm21623; let u5 := hm21630; let u6 := R.transF2 (R.symm 9 27 a0) u4; let u7 := R.transF1 (R.symm 9 27 a0) (R.symmF u2); let u8 := R.transF1 (R.symm 9 27 a0) u0; let u9 := of_f (fun u_h => c21700 u_h a2 u8); let u10 := R.transF1 (R.symm 0 18 u9) (R.symmF a1); let u11 := of_f (fun u_h => c21655 u10 a3 u_h); let u12 := R.transF2 (R.symm 5 27 u11) u4; let u13 := R.transF2 (R.symm 5 27 u11) (R.symmF u7); c21643 u13 u12 u6
  have c21727 : R.eq 5 27 = false → R.eq 0 1 = false → R.eq 0 27 = false → R.eq 1 27 = false → R.eq 5 20 = false → False := fun a0 a1 a2 a3 a4 => let u0 := hm21504; let u1 := hm21520; let u2 := hm21533; let u3 := hm21619; let u4 := hm21629; let u5 := hm21630; let u6 := of_f (fun u_h => c21655 u_h a3 a0); let u7 := of_f (fun u_h => c21647 a4 a0 u_h); let u8 := R.transF1 (R.symm 1 18 u6) a1; let u9 := R.transF1 (R.symm 13 27 u7) u0; c21700 u8 a2 u9
  have c21728 : R.eq 5 27 = true → R.eq 9 35 = false → R.eq 25 27 = false → False := fun a0 a1 a2 => let u0 := hm21545; let u1 := hm21623; let u2 := R.transF2 (R.symm 5 27 a0) u1; let u3 := R.transF2 (R.symm 5 27 a0) (R.symmF a2); c21643 u3 u2 a1
  have c21729 : R.eq 0 27 = false → R.eq 0 1 = false → R.eq 1 27 = false → R.eq 5 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 a3 a4 => let u0 := hm21446; let u1 := of_t (fun u_h => c21726 u_h a1 a0 a2); let u2 := of_f (fun u_h => c21727 a3 a1 a0 a2 u_h); let u3 := of_f (fun u_h => c21706 u_h u1 a4); R.transC u2 (R.symm 9 20 u3) u0
  have c21730 : R.eq 8 27 = true → R.eq 14 35 = true → False := fun a0 a1 => let u0 := hm21441; let u1 := hm21482; let u2 := hm21532; let u3 := hm21533; let u4 := hm21535; let u5 := hm21544; let u6 := hm21547; let u7 := hm21555; let u8 := hm21607; let u9 := hm21609; let u10 := hm21623; let u11 := hm21627; let u12 := hm21630; let u13 := R.transF1 (R.symm 8 27 a0) (R.symmF u6); let u14 := R.transF1 (R.symm 14 35 a1) u1; let u15 := R.transF1 (R.symm 14 35 a1) u7; let u16 := R.transF1 (R.symm 8 27 a0) u5; let u17 := R.transF1 (R.symm 8 27 a0) (R.symmF u2); let u18 := R.transF1 (R.symm 8 27 a0) u4; let u19 := of_t (fun u_h => c21728 u_h u15 u17); let u20 := R.symm 18 2 (r4_4 hr21515 (R.symmF u3) (R.symmF u19) (R.symmF u18) (R.symmF u12) (R.symmF u9)); let u21 := of_f (fun u_h => c21655 u_h u16 u19); let u22 := R.transF1 (R.symm 2 18 u20) u0; let u23 := R.transF1 u21 u22; let u24 := of_f (fun u_h => c21729 u_h u23 u16 u19 u13); let u25 := R.transF2 (R.symm 0 27 u24) u10; let u26 := of_f (fun u_h => c21703 u_h u25 u14); R.transC (R.symm 0 25 u26) u24 u17
  have c21731 : R.eq 0 27 = true → R.eq 14 35 = true → False := fun a0 a1 => let u0 := hm21441; let u1 := hm21482; let u2 := hm21504; let u3 := hm21520; let u4 := hm21528; let u5 := hm21532; let u6 := hm21535; let u7 := hm21545; let u8 := hm21566; let u9 := hm21604; let u10 := hm21607; let u11 := hm21609; let u12 := hm21617; let u13 := hm21623; let u14 := hm21627; let u15 := hm21629; let u16 := R.transF2 (R.symm 0 27 a0) u13; let u17 := R.transF1 (R.symm 0 27 a0) (R.symmF u0); let u18 := of_t (fun u_h => c21730 u_h a1); let u19 := R.transF2 (R.symm 14 35 a1) (R.symmF u13); let u20 := R.transF1 (R.symm 14 35 a1) u1; let u21 := of_f (fun u_h => c21703 u_h u16 u20); let u22 := R.transF1 a1 u16; let u23 := of_f (fun u_h => c21659 u_h u17 u18); let u24 := of_f (fun u_h => c21720 u_h u18 u19); let u25 := R.transF2 (R.symm 2 19 u23) (R.symmF u12); let u26 := R.transF2 u24 u5; let u27 := R.transF2 (R.symm 0 25 u21) (R.symmF u26); let u28 := R.transF2 (R.symm 0 25 u21) (R.symmF u7); let u29 := of_f (fun u_h => c21686 u_h u28 u25); let u30 := of_f (fun u_h => c21691 u28 u22 u_h); let u31 := R.transF2 (R.symm 0 5 u29) u3; let u32 := R.symm 20 4 (r4_1 hr21429 (R.symmF u15) (R.symmF u27) (R.symmF u2) (R.symmF u31) (R.symmF u8)); R.transC (R.symm 4 14 u30) u32 u4
  have c21732 : R.eq 2 27 = false → R.eq 14 35 = true → False := fun a0 a1 => let u0 := hm21438; let u1 := hm21441; let u2 := hm21447; let u3 := hm21482; let u4 := hm21532; let u5 := hm21535; let u6 := hm21547; let u7 := hm21549; let u8 := hm21604; let u9 := hm21607; let u10 := hm21623; let u11 := hm21627; let u12 := of_t (fun u_h => c21730 u_h a1); let u13 := R.transF2 (R.symm 14 35 a1) (R.symmF u10); let u14 := R.transF1 (R.symm 14 35 a1) u3; let u15 := R.transF1 (R.symm 14 35 a1) u6; let u16 := of_f (fun u_h => c21659 u_h a0 u12); let u17 := of_f (fun u_h => c21720 u_h u12 u13); let u18 := R.transF1 (R.symm 2 19 u16) u1; let u19 := R.transF2 u17 u4; let u20 := of_t (fun u_h => c21731 u_h a1); let u21 := of_f (fun u_h => c21656 u18 u20 u_h); let u22 := R.symm 35 19 (r4_1 hr21434 (R.symmF u10) (R.symmF u15) (R.symmF u2) (R.symmF u12) (R.symmF u8)); let u23 := R.transF1 (R.symm 19 35 u22) u18; let u24 := of_f (fun u_h => c21703 u_h u23 u14); let u25 := R.transF2 (R.symm 7 27 u21) (R.symmF u0); let u26 := R.transF1 a1 u23; let u27 := R.transF2 (R.symm 0 25 u24) (R.symmF u19); c21716 u26 u27 u25
  have c21733 : R.eq 14 35 = true → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21441; let u1 := hm21482; let u2 := hm21504; let u3 := hm21520; let u4 := hm21532; let u5 := hm21545; let u6 := hm21547; let u7 := hm21549; let u8 := hm21555; let u9 := hm21566; let u10 := hm21607; let u11 := hm21609; let u12 := hm21617; let u13 := hm21623; let u14 := hm21627; let u15 := hm21629; let u16 := of_f (fun u_h => c21732 u_h a0); let u17 := R.transF1 (R.symm 2 27 u16) u0; let u18 := of_t (fun u_h => c21730 u_h a0); let u19 := R.transF2 (R.symm 14 35 a0) (R.symmF u13); let u20 := R.transF1 (R.symm 14 35 a0) u1; let u21 := R.transF1 (R.symm 14 35 a0) u8; let u22 := R.transF1 (R.symm 14 35 a0) u6; let u23 := R.transF2 (R.symm 2 27 u16) u13; let u24 := of_f (fun u_h => c21720 u_h u18 u19); let u25 := of_f (fun u_h => c21722 u_h u23 u22); let u26 := R.transF2 u24 u4; let u27 := R.transF1 (R.symm 2 25 u25) u0; let u28 := R.trans 25 2 27 (R.symm 2 25 u25) u16; let u29 := R.transF2 (R.symm 2 25 u25) (R.symmF u5); let u30 := of_f (fun u_h => c21703 u27 u_h u20); let u31 := R.transF1 (R.symm 0 35 u30) (R.symmF u9); let u32 := R.transF1 (R.symm 25 27 u28) u10; let u33 := of_f (fun u_h => c21656 u_h u17 u32); let u34 := R.transF2 (R.symm 0 19 u33) (R.symmF u12); let u35 := of_f (fun u_h => c21686 u_h u34 u29); let u36 := R.trans 5 0 35 (R.symm 0 5 u35) u30; let u37 := R.transF1 (R.symm 5 35 u36) (R.symmF u3); let u38 := R.transF2 (R.symm 0 35 u30) (R.symmF u37); let u39 := R.transF2 (R.symm 0 35 u30) (R.symmF a1); let u40 := of_f (fun u_h => c21637 u_h u31 u21); let u41 := R.symm 20 4 (r4_1 hr21429 (R.symmF u15) (R.symmF u39) (R.symmF u2) (R.symmF u38) (R.symmF u9)); R.transC (R.symm 4 20 u41) u40 u26
  have c21734 : R.eq 2 27 = true → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21441; let u1 := hm21482; let u2 := hm21499; let u3 := hm21500; let u4 := hm21504; let u5 := hm21520; let u6 := hm21528; let u7 := hm21548; let u8 := hm21549; let u9 := hm21555; let u10 := hm21566; let u11 := hm21584; let u12 := hm21609; let u13 := hm21617; let u14 := hm21623; let u15 := hm21627; let u16 := of_t (fun u_h => c21733 u_h a1); let u17 := of_f (fun u_h => c21660 u_h u16 a1); let u18 := R.transF1 (R.symm 14 27 u17) u1; let u19 := R.transF1 (R.symm 2 27 a0) u0; let u20 := of_f (fun u_h => c21656 u_h u19 u18); let u21 := R.trans 2 27 14 a0 (R.symm 14 27 u17); let u22 := R.transF1 u17 u19; let u23 := R.transF2 (R.symm 0 19 u20) (R.symmF u13); let u24 := of_f (fun u_h => c21691 u23 u22 u_h); let u25 := R.transF2 (R.symm 4 14 u24) u11; let u26 := R.transF2 (R.symm 4 14 u24) u16; let u27 := R.symm 35 13 (r4_1 hr21489 (R.symmF u7) (R.symmF u26) (R.symmF u2) (R.symmF u25) (R.symmF u4)); let u28 := R.transF2 (R.symm 2 14 u21) (R.symmF u9); let u29 := of_f (fun u_h => c21686 u_h u23 u28); let u30 := R.transF1 (R.symm 13 35 u27) u5; let u31 := R.transF2 (R.symm 0 5 u29) u30; let u32 := of_f (fun u_h => c21678 u_h u31 u26); R.transC (R.symm 0 5 u29) u32 u3
  have c21735 : R.eq 14 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21441; let u1 := hm21482; let u2 := hm21499; let u3 := hm21500; let u4 := hm21504; let u5 := hm21520; let u6 := hm21528; let u7 := hm21535; let u8 := hm21547; let u9 := hm21548; let u10 := hm21549; let u11 := hm21566; let u12 := hm21584; let u13 := hm21604; let u14 := hm21609; let u15 := hm21617; let u16 := hm21623; let u17 := hm21627; let u18 := of_f (fun u_h => c21660 u_h a0 a1); let u19 := of_t (fun u_h => c21734 u_h a1); let u20 := R.transF1 u18 u19; let u21 := R.transF1 (R.symm 14 27 u18) u1; let u22 := R.transF1 (R.symm 14 27 u18) u8; let u23 := of_f (fun u_h => c21659 u_h u19 u22); let u24 := R.transF1 (R.symm 2 19 u23) u0; let u25 := R.transF2 (R.symm 2 19 u23) (R.symmF u15); let u26 := of_f (fun u_h => c21656 u24 u_h u21); let u27 := of_f (fun u_h => c21681 u25 u20 u_h); let u28 := R.transF2 (R.symm 0 27 u26) u16; let u29 := R.trans 0 27 14 u26 (R.symm 14 27 u18); let u30 := R.transF2 (R.symm 5 14 u27) a0; let u31 := R.transF2 (R.symm 5 14 u27) u12; let u32 := R.transF2 u27 u3; let u33 := R.transF2 (R.symm 0 14 u29) u32; let u34 := R.symm 35 13 (r4_1 hr21490 (R.symmF u9) (R.symmF u30) (R.symmF u2) (R.symmF u31) (R.symmF u5)); let u35 := of_f (fun u_h => c21678 u33 u28 u_h); R.transC u35 (R.symm 13 35 u34) u4
  have c21736 : R.eq 20 35 = false → False := fun a0 => let u0 := of_t (fun u_h => c21733 u_h a0); c21735 u0 a0
  have c21748 : R.eq 0 26 = true → False := fun a0 => let u0 := hm21441; let u1 := hm21446; let u2 := hm21452; let u3 := hm21499; let u4 := hm21504; let u5 := hm21520; let u6 := hm21528; let u7 := hm21548; let u8 := hm21566; let u9 := hm21569; let u10 := hm21584; let u11 := hm21593; let u12 := hm21609; let u13 := hm21629; let u14 := of_f (fun u_h => c21736 u_h); let u15 := R.transF1 (R.symm 20 35 u14) u6; let u16 := R.transF1 (R.symm 20 35 u14) u13; let u17 := R.transF1 (R.symm 20 35 u14) u2; let u18 := R.transF2 (R.symm 0 26 a0) (R.symmF u10); let u19 := R.transF2 (R.symm 0 26 a0) (R.symmF u3); let u20 := R.transF1 (R.symm 0 26 a0) (R.symmF u0); let u21 := R.symm 35 2 (r4_2 hr21541 (R.symmF u7) (R.symmF u17) (R.symmF u9) (R.symmF u20) (R.symmF u11)); let u22 := R.transF1 (R.symm 0 26 a0) (R.symmF u8); let u23 := R.symm 35 4 (r4_2 hr21489 (R.symmF u7) (R.symmF u16) (R.symmF u3) (R.symmF u22) (R.symmF u4)); let u24 := R.transF2 (R.symm 2 35 u21) (R.symmF u16); let u25 := of_f (fun u_h => c21639 u_h u19 u24); let u26 := R.transF2 (R.symm 0 5 u25) u1; let u27 := of_f (fun u_h => c21691 u26 u18 u_h); R.transC (R.symm 4 14 u27) u23 u15
  exact let u0 := hm21441; let u1 := hm21446; let u2 := hm21452; let u3 := hm21488; let u4 := hm21499; let u5 := hm21504; let u6 := hm21520; let u7 := hm21528; let u8 := hm21548; let u9 := hm21566; let u10 := hm21569; let u11 := hm21584; let u12 := hm21593; let u13 := hm21601; let u14 := hm21609; let u15 := hm21629; let u16 := of_f (fun u_h => c21736 u_h); let u17 := R.transF1 (R.symm 20 35 u16) u7; let u18 := R.transF1 (R.symm 20 35 u16) u15; let u19 := R.transF1 (R.symm 20 35 u16) u2; let u20 := R.transF1 (R.symm 20 35 u16) u3; let u21 := of_t (fun u_h => c21748 u_h); let u22 := of_f (fun u_h => c21699 u21 u_h u20); let u23 := R.transF1 (R.symm 0 35 u22) (R.symmF u0); let u24 := R.transF1 (R.symm 0 35 u22) (R.symmF u9); let u25 := R.transF2 (R.symm 0 35 u22) (R.symmF u17); let u26 := R.transF2 (R.symm 0 35 u22) (R.symmF u18); let u27 := R.symm 26 2 (r4_4 hr21541 (R.symmF u8) (R.symmF u19) (R.symmF u23) (R.symmF u10) (R.symmF u12)); let u28 := R.symm 26 4 (r4_4 hr21489 (R.symmF u8) (R.symmF u18) (R.symmF u24) (R.symmF u4) (R.symmF u5)); let u29 := R.transF2 (R.symm 2 26 u27) (R.symmF u4); let u30 := R.transF2 (R.symm 4 26 u28) (R.symmF u11); let u31 := of_f (fun u_h => c21639 u_h u26 u29); let u32 := of_f (fun u_h => c21691 u_h u25 u30); R.transC (R.symm 0 5 u31) u32 u1

theorem bad24_182 : ¬ PathGood 2 4 (codeToTourney 9 256) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 256 c
  have hm21438 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm21452 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm21656 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21443 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21447 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm21557 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm21590 : R.eq 19 34 = false := R.symmF (hm2_of hnomono 8 6 4 rfl)
  have hm21647 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm21492 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm21524 : R.eq 20 34 = false := R.symmF (hm2_of hnomono 8 6 5 rfl)
  have hm21568 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21485 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm21610 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm21658 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21424 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm21523 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm21586 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21466 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm21582 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm21659 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm21547 : R.eq 8 23 = false := R.symmF (hm2_of hnomono 7 2 4 rfl)
  have hm21596 : R.eq 23 35 = false := R.symmF (hm2_of hnomono 8 7 2 rfl)
  have hm21570 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm21448 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm21533 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm21560 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21505 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm21530 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm21645 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm21562 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm21592 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm21436 : R.eq 18 34 = false := R.symmF (hm2_of hnomono 8 6 3 rfl)
  have hm21649 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm21442 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21600 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm21540 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm21541 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm21527 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm21496 : R.eq 24 35 = false := R.symmF (hm2_of hnomono 8 7 3 rfl)
  have hm21506 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm21661 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm21504 : R.eq 17 34 = false := R.symmF (hm2_of hnomono 8 6 2 rfl)
  have hm21546 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm21662 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm21455 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm21478 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm21491 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm21563 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm21619 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm21510 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm21628 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm21634 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21423 : R.eq 12 33 = false := R.symmF (hm2_of hnomono 8 5 2 rfl)
  have hm21475 : R.eq 11 33 = false := R.symmF (hm2_of hnomono 8 5 1 rfl)
  have hm21643 : R.eq 13 33 = false := R.symmF (hm2_of hnomono 8 5 3 rfl)
  have hm21453 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm21508 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hr21450 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 12 = false → R.eq 27 20 = false → R.eq 27 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 8 7 6 5 2 rfl
  have hr21470 : R.eq 35 25 = false → R.eq 35 9 = false → R.eq 35 5 = false → R.eq 25 9 = false → R.eq 25 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 8 7 4 3 2 rfl
  have hr21500 : R.eq 34 19 = false → R.eq 34 9 = false → R.eq 34 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 8 6 4 3 2 rfl
  have hr21521 : R.eq 34 20 = false → R.eq 34 11 = false → R.eq 34 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 8 6 5 1 0 rfl
  have hr21531 : R.eq 26 14 = false → R.eq 26 7 = false → R.eq 26 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 5 4 1 0 rfl
  have hr21543 : R.eq 8 9 = false → R.eq 8 4 = false → R.eq 8 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 4 3 1 0 rfl
  have hr21545 : R.eq 17 8 = false → R.eq 17 7 = false → R.eq 17 0 = false → R.eq 8 7 = false → R.eq 8 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 2 4 1 0 rfl
  have hr21549 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 8 = false → R.eq 27 17 = false → R.eq 27 8 = false → R.eq 17 8 = false → False := hr4_of hnorain 8 7 6 2 4 rfl
  have hr21551 : R.eq 35 23 = false → R.eq 35 8 = false → R.eq 35 7 = false → R.eq 23 8 = false → R.eq 23 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 8 7 2 4 1 rfl
  have hr21559 : R.eq 26 14 = false → R.eq 26 9 = false → R.eq 26 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 7 5 4 3 2 rfl
  have hr21569 : R.eq 35 27 = false → R.eq 35 19 = false → R.eq 35 9 = false → R.eq 27 19 = false → R.eq 27 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 8 7 6 4 3 rfl
  have hr21583 : R.eq 35 26 = false → R.eq 35 14 = false → R.eq 35 6 = false → R.eq 26 14 = false → R.eq 26 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 8 7 5 4 0 rfl
  have hr21597 : R.eq 26 13 = false → R.eq 26 5 = false → R.eq 26 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 7 5 3 2 4 rfl
  have hr21614 : R.eq 35 26 = false → R.eq 35 12 = false → R.eq 35 8 = false → R.eq 26 12 = false → R.eq 26 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 8 7 5 2 4 rfl
  have hr21618 : R.eq 34 18 = false → R.eq 34 4 = false → R.eq 34 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 8 6 3 1 0 rfl
  have hr21627 : R.eq 35 23 = false → R.eq 35 2 = false → R.eq 35 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 8 7 2 1 0 rfl
  have hr21629 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 1 = false → R.eq 27 17 = false → R.eq 27 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 8 7 6 2 0 rfl
  have hr21632 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr21633 : R.eq 34 20 = false → R.eq 34 14 = false → R.eq 34 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 8 6 5 4 3 rfl
  have hr21637 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 2 = false → R.eq 27 17 = false → R.eq 27 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 8 7 6 2 1 rfl
  have hr21638 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 7 6 4 3 2 rfl
  have hr21641 : R.eq 35 24 = false → R.eq 35 5 = false → R.eq 35 8 = false → R.eq 24 5 = false → R.eq 24 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 8 7 3 2 4 rfl
  have hr21651 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr21482 : R.eq 35 27 = false → R.eq 35 18 = false → R.eq 35 5 = false → R.eq 27 18 = false → R.eq 27 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 8 7 6 3 2 rfl
  have hr21511 : R.eq 5 8 = false → R.eq 5 7 = false → R.eq 5 0 = false → R.eq 8 7 = false → R.eq 8 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 3 2 4 1 0 rfl
  have hr21449 : R.eq 35 27 = false → R.eq 35 18 = false → R.eq 35 4 = false → R.eq 27 18 = false → R.eq 27 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 8 7 6 3 1 rfl
  have hr21493 : R.eq 35 26 = false → R.eq 35 13 = false → R.eq 35 4 = false → R.eq 26 13 = false → R.eq 26 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 8 7 5 3 1 rfl
  have hr21444 : R.eq 34 20 = false → R.eq 34 12 = false → R.eq 34 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 8 6 5 2 0 rfl
  have hr21459 : R.eq 26 13 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 5 3 1 0 rfl
  have hr21426 : R.eq 13 5 = false → R.eq 13 8 = false → R.eq 13 7 = false → R.eq 5 8 = false → R.eq 5 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 5 3 2 4 1 rfl
  have hr21556 : R.eq 35 26 = false → R.eq 35 12 = false → R.eq 35 2 = false → R.eq 26 12 = false → R.eq 26 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 8 7 5 2 1 rfl
  have hr21425 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr21577 : R.eq 18 5 = false → R.eq 18 8 = false → R.eq 18 7 = false → R.eq 5 8 = false → R.eq 5 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 6 3 2 4 1 rfl
  have hr21472 : R.eq 33 13 = false → R.eq 33 4 = false → R.eq 33 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 8 5 3 1 0 rfl
  have c21665 : R.eq 12 27 = false → R.eq 12 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21438; let u1 := hm21452; let u2 := hm21656; hr21450 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21676 : R.eq 5 25 = false → R.eq 5 35 = false → R.eq 9 35 = false → False := fun a0 a1 a2 => let u0 := hm21443; let u1 := hm21447; let u2 := hm21557; hr21470 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21691 : R.eq 5 19 = false → R.eq 5 34 = false → R.eq 9 34 = false → False := fun a0 a1 a2 => let u0 := hm21447; let u1 := hm21590; let u2 := hm21647; hr21500 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21700 : R.eq 0 20 = false → R.eq 0 34 = false → R.eq 11 34 = false → False := fun a0 a1 a2 => let u0 := hm21492; let u1 := hm21524; let u2 := hm21568; hr21521 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21705 : R.eq 0 14 = false → R.eq 0 26 = false → R.eq 7 26 = false → False := fun a0 a1 a2 => let u0 := hm21485; let u1 := hm21610; let u2 := hm21658; hr21531 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21712 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm21424; let u1 := hm21523; let u2 := hm21586; hr21543 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c21714 : R.eq 0 8 = false → R.eq 0 17 = false → R.eq 7 17 = false → False := fun a0 a1 a2 => let u0 := hm21466; let u1 := hm21582; let u2 := hm21658; hr21545 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21715 : R.eq 8 27 = false → R.eq 8 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21466; let u1 := hm21656; let u2 := hm21659; hr21549 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21717 : R.eq 7 23 = false → R.eq 7 35 = false → R.eq 8 35 = false → False := fun a0 a1 a2 => let u0 := hm21547; let u1 := hm21582; let u2 := hm21596; hr21551 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21722 : R.eq 5 14 = false → R.eq 5 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm21447; let u1 := hm21570; let u2 := hm21610; hr21559 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21727 : R.eq 9 27 = false → R.eq 9 35 = false → R.eq 19 35 = false → False := fun a0 a1 a2 => let u0 := hm21448; let u1 := hm21647; let u2 := hm21656; hr21569 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21737 : R.eq 6 26 = false → R.eq 6 35 = false → R.eq 14 35 = false → False := fun a0 a1 a2 => let u0 := hm21533; let u1 := hm21560; let u2 := hm21610; hr21583 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21746 : R.eq 5 26 = false → R.eq 8 13 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm21505; let u1 := hm21530; let u2 := hm21645; hr21597 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c21757 : R.eq 8 26 = false → R.eq 8 35 = false → R.eq 12 35 = false → False := fun a0 a1 a2 => let u0 := hm21560; let u1 := hm21562; let u2 := hm21592; hr21614 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21760 : R.eq 0 18 = false → R.eq 0 34 = false → R.eq 4 34 = false → False := fun a0 a1 a2 => let u0 := hm21436; let u1 := hm21586; let u2 := hm21649; hr21618 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21765 : R.eq 0 23 = false → R.eq 0 35 = false → R.eq 2 35 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21596; let u2 := hm21600; hr21627 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21766 : R.eq 1 27 = false → R.eq 1 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21540; let u1 := hm21656; let u2 := hm21659; hr21629 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21769 : R.eq 0 20 = false → R.eq 0 27 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm21438; let u1 := hm21492; let u2 := hm21568; hr21632 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21770 : R.eq 9 20 = false → R.eq 9 34 = false → R.eq 14 34 = false → False := fun a0 a1 a2 => let u0 := hm21524; let u1 := hm21541; let u2 := hm21570; hr21633 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21772 : R.eq 2 27 = false → R.eq 2 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21527; let u1 := hm21656; let u2 := hm21659; hr21637 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21773 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm21447; let u1 := hm21448; let u2 := hm21647; hr21638 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21775 : R.eq 5 35 = false → R.eq 8 24 = false → R.eq 8 35 = false → False := fun a0 a1 a2 => let u0 := hm21496; let u1 := hm21506; let u2 := hm21645; hr21641 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c21780 : R.eq 5 20 = false → R.eq 8 13 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm21530; let u1 := hm21645; let u2 := hm21661; hr21651 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c21787 : R.eq 12 27 = true → R.eq 34 35 = true → False := fun a0 a1 => let u0 := hm21436; let u1 := hm21447; let u2 := hm21504; let u3 := hm21523; let u4 := hm21546; let u5 := hm21562; let u6 := hm21590; let u7 := hm21645; let u8 := hm21647; let u9 := hm21656; let u10 := hm21659; let u11 := hm21662; let u12 := R.transF1 (R.symm 12 27 a0) u5; let u13 := R.transF1 (R.symm 34 35 a1) u6; let u14 := R.transF1 (R.symm 34 35 a1) u2; let u15 := of_f (fun u_h => c21715 u12 u_h u14); let u16 := R.transF1 (R.symm 8 35 u15) (R.symmF u3); let u17 := R.transF1 (R.symm 8 35 u15) u7; let u18 := of_f (fun u_h => c21727 u_h u16 u13); let u19 := R.transF1 (R.symm 34 35 a1) u0; let u20 := R.transF1 (R.symm 9 27 u18) u1; hr21482 (R.symmF u9) (R.symmF u19) (R.symmF u17) (R.symmF u4) (R.symmF u20) (R.symmF u11)
  have c21788 : R.eq 34 35 = true → False := fun a0 => let u0 := hm21442; let u1 := hm21447; let u2 := hm21452; let u3 := hm21455; let u4 := hm21478; let u5 := hm21491; let u6 := hm21504; let u7 := hm21523; let u8 := hm21524; let u9 := hm21562; let u10 := hm21563; let u11 := hm21582; let u12 := hm21586; let u13 := hm21590; let u14 := hm21619; let u15 := hm21645; let u16 := hm21647; let u17 := hm21656; let u18 := hm21658; let u19 := hm21659; let u20 := of_t (fun u_h => c21787 u_h a0); let u21 := R.transF1 (R.symm 34 35 a0) u8; let u22 := of_f (fun u_h => c21665 u20 u_h u21); let u23 := R.transF1 (R.symm 12 35 u22) u3; let u24 := R.transF1 (R.symm 12 35 u22) u14; let u25 := R.transF1 (R.symm 12 35 u22) u9; let u26 := R.transF1 (R.symm 34 35 a0) u13; let u27 := R.transF1 (R.symm 34 35 a0) u6; let u28 := of_f (fun u_h => c21766 u_h u23 u27); let u29 := of_f (fun u_h => c21772 u_h u24 u27); let u30 := of_f (fun u_h => c21715 u_h u25 u27); let u31 := R.transF1 (R.symm 1 27 u28) (R.symmF u4); let u32 := R.transF1 (R.symm 2 27 u29) u0; let u33 := R.transF1 u30 u32; let u34 := R.transF1 (R.symm 8 27 u30) (R.symmF u7); let u35 := of_f (fun u_h => c21773 u_h u31 u34); let u36 := of_f (fun u_h => c21727 u34 u_h u26); let u37 := R.transF2 (R.symm 5 19 u35) (R.symmF u10); let u38 := R.transF1 (R.symm 9 35 u36) u1; let u39 := R.symm 5 0 (r4_2 hr21511 u15 u37 (R.symmF u11) (R.symmF u33) (R.symmF u18)); let u40 := of_f (fun u_h => c21775 u38 u_h u25); let u41 := R.transF2 (R.symm 0 5 u39) u1; let u42 := R.transF1 u40 u5; c21712 u33 u41 u42
  have c21789 : R.eq 12 35 = true → R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21447; let u2 := hm21455; let u3 := hm21478; let u4 := hm21491; let u5 := hm21505; let u6 := hm21510; let u7 := hm21523; let u8 := hm21530; let u9 := hm21546; let u10 := hm21560; let u11 := hm21562; let u12 := hm21563; let u13 := hm21582; let u14 := hm21586; let u15 := hm21596; let u16 := hm21619; let u17 := hm21628; let u18 := hm21645; let u19 := hm21647; let u20 := hm21649; let u21 := hm21656; let u22 := hm21658; let u23 := hm21659; let u24 := hm21662; let u25 := R.transF1 (R.symm 12 35 a0) u2; let u26 := of_f (fun u_h => c21766 u_h u25 a1); let u27 := R.transF1 (R.symm 12 35 a0) u16; let u28 := of_f (fun u_h => c21772 u_h u27 a1); let u29 := R.transF1 (R.symm 12 35 a0) u11; let u30 := of_f (fun u_h => c21715 u_h u29 a1); let u31 := R.transF1 (R.symm 1 27 u26) (R.symmF u3); let u32 := R.transF1 (R.symm 2 27 u28) u0; let u33 := R.transF1 u30 u32; let u34 := R.transF1 (R.symm 8 27 u30) (R.symmF u7); let u35 := of_f (fun u_h => c21773 u_h u31 u34); let u36 := R.transF2 (R.symm 5 19 u35) (R.symmF u12); let u37 := R.symm 5 0 (r4_2 hr21511 u18 u36 (R.symmF u13) (R.symmF u33) (R.symmF u22)); let u38 := R.transF2 (R.symm 0 5 u37) u1; let u39 := of_f (fun u_h => c21712 u33 u38 u_h); let u40 := R.transF2 u39 u4; let u41 := of_f (fun u_h => c21775 u_h u40 u29); let u42 := R.transF1 (R.symm 5 35 u41) (R.symmF u1); let u43 := R.transF1 (R.symm 5 35 u41) (R.symmF u8); let u44 := R.transF1 (R.symm 5 35 u41) (R.symmF u24); let u45 := of_f (fun u_h => c21727 u34 u42 u_h); let u46 := R.transF1 (R.symm 19 35 u45) u12; let u47 := of_f (fun u_h => c21717 u_h u46 u29); let u48 := R.transF1 (R.symm 7 23 u47) u22; let u49 := of_f (fun u_h => c21765 u48 u_h u27); let u50 := R.transF1 (R.symm 0 35 u49) (R.symmF u14); let u51 := R.transF2 (R.symm 0 35 u49) (R.symmF a2); let u52 := R.symm 27 4 (r4_4 hr21449 (R.symmF u21) (R.symmF u44) (R.symmF u50) (R.symmF u9) (R.symmF u20)); let u53 := R.symm 26 4 (r4_4 hr21493 (R.symmF u10) (R.symmF u43) (R.symmF u50) (R.symmF u5) (R.symmF u6)); let u54 := of_f (fun u_h => c21769 u51 u32 u_h); let u55 := R.trans 26 4 27 (R.symm 4 26 u53) u52; R.transC u54 (R.symm 26 27 u55) u17
  have c21790 : R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21442; let u1 := hm21447; let u2 := hm21452; let u3 := hm21455; let u4 := hm21505; let u5 := hm21510; let u6 := hm21523; let u7 := hm21524; let u8 := hm21530; let u9 := hm21557; let u10 := hm21560; let u11 := hm21562; let u12 := hm21582; let u13 := hm21586; let u14 := hm21592; let u15 := hm21619; let u16 := hm21634; let u17 := hm21645; let u18 := hm21649; let u19 := hm21656; let u20 := hm21658; let u21 := hm21659; let u22 := hm21662; let u23 := of_t (fun u_h => c21788 u_h); let u24 := of_t (fun u_h => c21789 u_h a0 a1); let u25 := of_f (fun u_h => c21665 u_h u24 a1); let u26 := R.transF1 (R.symm 12 27 u25) u3; let u27 := R.transF1 (R.symm 12 27 u25) u15; let u28 := R.transF1 (R.symm 12 27 u25) u11; let u29 := of_f (fun u_h => c21766 u26 u_h a0); let u30 := of_f (fun u_h => c21772 u27 u_h a0); let u31 := of_f (fun u_h => c21715 u28 u_h a0); let u32 := R.transF1 (R.symm 8 35 u31) (R.symmF u6); let u33 := R.transF1 (R.symm 8 35 u31) u17; let u34 := of_f (fun u_h => c21676 u_h u33 u32); let u35 := R.transF2 (R.symm 1 35 u29) (R.symmF u23); let u36 := R.transF2 (R.symm 1 35 u29) (R.symmF a1); let u37 := R.transF1 (R.symm 2 35 u30) u0; let u38 := R.transF2 (R.symm 8 35 u31) (R.symmF u23); let u39 := R.transF2 (R.symm 8 35 u31) (R.symmF u10); let u40 := R.transF1 u31 u37; let u41 := R.transF2 (R.symm 5 25 u34) (R.symmF u16); let u42 := R.symm 34 12 (r4_1 hr21444 (R.symmF u7) (R.symmF u35) (R.symmF u2) (R.symmF u36) (R.symmF u3)); let u43 := R.symm 5 0 (r4_2 hr21511 u17 u41 (R.symmF u12) (R.symmF u40) (R.symmF u20)); let u44 := R.transF1 (R.symm 12 34 u42) (R.symmF u14); let u45 := R.transF2 (R.symm 0 5 u43) u22; let u46 := R.transF2 (R.symm 0 5 u43) u8; let u47 := R.transF2 (R.symm 0 5 u43) u1; let u48 := of_f (fun u_h => c21712 u40 u47 u_h); let u49 := R.transF2 (R.symm 4 8 u48) u39; let u50 := R.symm 26 0 (r4_2 hr21459 (R.symmF u4) (R.symmF u49) (R.symmF u5) (R.symmF u46) (R.symmF u13)); let u51 := R.transF2 (R.symm 4 8 u48) u38; let u52 := R.transF2 (R.symm 0 26 u50) u44; c21760 u45 u52 u51
  have c21791 : R.eq 12 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21438; let u1 := hm21442; let u2 := hm21447; let u3 := hm21466; let u4 := hm21485; let u5 := hm21491; let u6 := hm21505; let u7 := hm21510; let u8 := hm21523; let u9 := hm21527; let u10 := hm21530; let u11 := hm21541; let u12 := hm21546; let u13 := hm21560; let u14 := hm21563; let u15 := hm21570; let u16 := hm21582; let u17 := hm21586; let u18 := hm21592; let u19 := hm21596; let u20 := hm21610; let u21 := hm21619; let u22 := hm21645; let u23 := hm21647; let u24 := hm21649; let u25 := hm21656; let u26 := hm21658; let u27 := hm21659; let u28 := hm21661; let u29 := hm21662; let u30 := of_f (fun u_h => c21790 u_h a1); let u31 := R.transF1 (R.symm 17 35 u30) u9; let u32 := R.transF1 (R.symm 17 35 u30) u3; let u33 := of_f (fun u_h => c21757 u_h u32 a0); let u34 := R.transF2 (R.symm 8 26 u33) (R.symmF u6); let u35 := R.transF1 (R.symm 8 26 u33) (R.symmF u8); let u36 := R.transF1 (R.symm 8 26 u33) u22; let u37 := of_f (fun u_h => c21722 u_h u36 u35); let u38 := R.transF2 (R.symm 5 14 u37) (R.symmF u4); let u39 := R.transF2 (R.symm 5 14 u37) u11; let u40 := R.symm 13 7 (r4_2 hr21426 (R.symmF u10) (R.symmF u34) u22 u38 (R.symmF u16)); let u41 := of_f (fun u_h => c21780 u39 u34 u_h); let u42 := R.transF1 (R.symm 7 13 u40) u26; let u43 := R.trans 20 8 26 (R.symm 8 20 u41) u33; let u44 := R.symm 26 2 (r4_4 hr21556 (R.symmF u13) (R.symmF a0) (R.symmF u31) (R.symmF u18) (R.symmF u21)); let u45 := R.transF1 (R.symm 8 26 u33) u16; let u46 := R.transF2 (R.symm 7 13 u40) u28; let u47 := R.transF2 u43 u0; let u48 := R.transF1 (R.symm 2 26 u44) u1; let u49 := of_f (fun u_h => c21705 u_h u48 u45); let u50 := R.transF1 u33 u48; let u51 := R.symm 26 4 (r4_1 hr21459 (R.symmF u6) (R.symmF u48) (R.symmF u7) (R.symmF u42) (R.symmF u17)); let u52 := R.transF2 (R.symm 4 26 u51) u47; let u53 := R.transF2 (R.symm 0 14 u49) (R.symmF u15); let u54 := of_f (fun u_h => c21712 u50 u53 u_h); let u55 := R.transF2 u54 u5; let u56 := of_f (fun u_h => c21775 u_h u55 u32); let u57 := R.transF1 (R.symm 5 35 u56) (R.symmF u2); let u58 := R.transF1 (R.symm 5 35 u56) (R.symmF u29); let u59 := R.symm 35 4 (r4_2 hr21449 (R.symmF u25) (R.symmF u58) (R.symmF u12) (R.symmF u52) (R.symmF u24)); let u60 := R.transF1 (R.symm 4 35 u59) u17; let u61 := of_f (fun u_h => c21765 u_h u60 u31); let u62 := R.transF1 u30 u60; let u63 := R.transF1 (R.symm 0 23 u61) (R.symmF u26); let u64 := of_f (fun u_h => c21714 u50 u62 u_h); let u65 := of_f (fun u_h => c21717 u63 u_h u32); let u66 := R.transF2 (R.symm 7 17 u64) u27; let u67 := R.transF1 (R.symm 7 35 u65) (R.symmF u14); let u68 := R.symm 27 14 (r4_1 hr21425 (R.symmF u0) (R.symmF u66) (R.symmF u11) (R.symmF u46) (R.symmF u4)); let u69 := of_f (fun u_h => c21727 u_h u57 u67); R.transC u69 (R.symm 14 27 u68) u15
  have c21792 : R.eq 4 27 = false → R.eq 0 8 = false → R.eq 0 27 = false → R.eq 4 35 = false → R.eq 7 23 = true → R.eq 17 35 = true → R.eq 27 34 = true → False := fun a0 a1 _ a3 a4 a5 _ => let u0 := hm21452; let u1 := hm21466; let u2 := hm21485; let u3 := hm21491; let u4 := hm21523; let u5 := hm21527; let u6 := hm21546; let u7 := hm21563; let u8 := hm21570; let u9 := hm21582; let u10 := hm21586; let u11 := hm21590; let u12 := hm21610; let u13 := hm21645; let u14 := hm21647; let u15 := hm21649; let u16 := hm21656; let u17 := hm21658; let u18 := hm21662; let u19 := of_t (fun u_h => c21788 u_h); let u20 := R.transF1 (R.symm 17 35 a5) u5; let u21 := R.transF1 (R.symm 17 35 a5) u1; let u22 := R.transF1 (R.symm 7 23 a4) u17; let u23 := of_f (fun u_h => c21765 u22 u_h u20); let u24 := R.transF2 (R.symm 0 35 u23) (R.symmF u19); let u25 := R.transF1 (R.symm 0 35 u23) (R.symmF u17); let u26 := R.symm 35 18 (r4_1 hr21449 (R.symmF u16) (R.symmF a3) (R.symmF u6) (R.symmF a0) (R.symmF u15)); let u27 := R.transF1 u26 u25; let u28 := R.transF1 (R.symm 18 35 u26) u18; let u29 := of_f (fun u_h => c21775 u28 u_h u21); let u30 := R.transF1 u29 u3; let u31 := of_f (fun u_h => c21712 a1 u_h u30); let u32 := R.transF1 u26 u21; let u33 := r4_4 hr21577 (R.symmF u18) (R.symmF u32) (R.symmF u27) u13 (R.symmF u9); let u34 := R.transF2 (R.symm 5 7 u33) u7; let u35 := R.transF2 (R.symm 5 7 u33) u2; let u36 := R.transF2 u31 u24; let u37 := of_f (fun u_h => c21691 u34 u_h u36); let u38 := R.transF1 (R.symm 5 34 u37) (R.symmF u35); let u39 := of_f (fun u_h => c21770 u_h u36 u38); let u40 := R.trans 0 9 20 u31 u39; let u41 := R.trans 20 0 35 (R.symm 0 20 u40) u23; let u42 := R.transF1 (R.symm 20 35 u41) u0; let u43 := of_f (fun u_h => c21757 u_h u21 u42); let u44 := R.transF1 (R.symm 8 26 u43) (R.symmF u4); let u45 := R.transF1 (R.symm 8 26 u43) u13; c21722 u35 u45 u44
  have c21793 : R.eq 0 35 = true → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21423; let u1 := hm21424; let u2 := hm21466; let u3 := hm21475; let u4 := hm21485; let u5 := hm21491; let u6 := hm21505; let u7 := hm21510; let u8 := hm21524; let u9 := hm21530; let u10 := hm21560; let u11 := hm21563; let u12 := hm21568; let u13 := hm21582; let u14 := hm21586; let u15 := hm21590; let u16 := hm21596; let u17 := hm21628; let u18 := hm21643; let u19 := hm21645; let u20 := hm21647; let u21 := hm21656; let u22 := hm21658; let u23 := of_t (fun u_h => c21788 u_h); let u24 := of_f (fun u_h => c21790 u_h a1); let u25 := R.transF1 (R.symm 17 35 u24) u2; let u26 := R.transF2 (R.symm 0 35 a0) (R.symmF u23); let u27 := R.transF2 (R.symm 0 35 a0) (R.symmF u21); let u28 := R.transF2 (R.symm 0 35 a0) (R.symmF a1); let u29 := R.transF1 (R.symm 0 35 a0) (R.symmF u14); let u30 := R.transF1 (R.symm 0 35 a0) (R.symmF u22); let u31 := of_f (fun u_h => c21717 u_h u30 u25); let u32 := R.transF2 (R.symm 0 35 a0) (R.symmF u25); let u33 := of_f (fun u_h => c21791 u_h a1); let u34 := of_f (fun u_h => c21700 u28 u26 u_h); let u35 := of_f (fun u_h => c21769 u28 u27 u_h); let u36 := R.trans 0 35 12 a0 (R.symm 12 35 u33); let u37 := R.trans 27 11 34 (R.symm 11 27 u35) u34; let u38 := R.transF2 u35 u3; let u39 := R.transF1 (R.symm 11 27 u35) (R.symmF u17); let u40 := R.transF2 (R.symm 0 12 u36) u0; let u41 := of_f (fun u_h => c21792 u_h u32 u27 u29 u31 u24 u37); let u42 := R.trans 4 27 34 u41 u37; let u43 := R.transF2 (R.symm 4 27 u41) u38; let u44 := R.transF2 (R.symm 4 27 u41) (R.symmF u39); let u45 := R.transF1 (R.symm 4 34 u42) (R.symmF u1); let u46 := R.symm 13 0 (r4_4 hr21472 (R.symmF u18) (R.symmF u43) (R.symmF u40) (R.symmF u7) (R.symmF u14)); let u47 := R.symm 35 13 (r4_1 hr21493 (R.symmF u10) (R.symmF u29) (R.symmF u6) (R.symmF u44) (R.symmF u7)); let u48 := R.transF1 (R.symm 0 13 u46) (R.symmF u22); let u49 := R.transF1 (R.symm 0 13 u46) (R.symmF u32); let u50 := R.transF1 (R.symm 13 35 u47) u9; let u51 := of_f (fun u_h => c21775 u50 u_h u25); let u52 := R.transF1 u51 u5; let u53 := of_f (fun u_h => c21712 u32 u_h u52); let u54 := r4_4 hr21426 (R.symmF u9) (R.symmF u49) (R.symmF u48) u19 (R.symmF u13); let u55 := R.transF2 u53 u28; let u56 := R.transF2 (R.symm 5 7 u54) u11; let u57 := R.transF2 (R.symm 5 7 u54) u4; let u58 := of_f (fun u_h => c21770 u55 u45 u_h); let u59 := of_f (fun u_h => c21691 u56 u_h u45); R.transC u59 (R.symm 14 34 u58) u57
  have c21794 : R.eq 20 35 = false → False := fun a0 => let u0 := hm21438; let u1 := hm21447; let u2 := hm21466; let u3 := hm21485; let u4 := hm21491; let u5 := hm21527; let u6 := hm21541; let u7 := hm21547; let u8 := hm21563; let u9 := hm21570; let u10 := hm21582; let u11 := hm21586; let u12 := hm21596; let u13 := hm21645; let u14 := hm21647; let u15 := hm21656; let u16 := hm21658; let u17 := hm21659; let u18 := of_f (fun u_h => c21790 u_h a0); let u19 := of_t (fun u_h => c21793 u_h a0); let u20 := R.transF1 u18 u19; let u21 := R.transF2 (R.symm 17 35 u18) (R.symmF a0); let u22 := R.transF1 (R.symm 17 35 u18) u5; let u23 := R.transF1 (R.symm 17 35 u18) u2; let u24 := of_f (fun u_h => c21765 u_h u19 u22); let u25 := R.transF2 (R.symm 0 23 u24) (R.symmF u7); let u26 := R.transF1 (R.symm 0 23 u24) (R.symmF u16); let u27 := of_f (fun u_h => c21714 u25 u20 u_h); let u28 := of_f (fun u_h => c21717 u26 u_h u23); let u29 := R.transF2 (R.symm 7 17 u27) u17; let u30 := R.transF2 (R.symm 7 17 u27) u21; let u31 := R.transF1 (R.symm 7 35 u28) (R.symmF u8); let u32 := R.symm 27 14 (r4_1 hr21425 (R.symmF u0) (R.symmF u29) (R.symmF u6) (R.symmF u30) (R.symmF u3)); let u33 := R.transF1 (R.symm 14 27 u32) u9; let u34 := of_f (fun u_h => c21727 u33 u_h u31); let u35 := R.transF1 u34 u19; let u36 := R.transF1 (R.symm 9 35 u34) u1; let u37 := of_f (fun u_h => c21712 u25 u35 u_h); let u38 := of_f (fun u_h => c21775 u36 u_h u23); R.transC u37 u38 u4
  have c21806 : R.eq 8 26 = true → False := fun a0 => let u0 := hm21505; let u1 := hm21523; let u2 := hm21541; let u3 := hm21560; let u4 := hm21570; let u5 := hm21610; let u6 := hm21645; let u7 := hm21661; let u8 := of_f (fun u_h => c21794 u_h); let u9 := R.transF2 (R.symm 20 35 u8) (R.symmF u3); let u10 := R.transF2 (R.symm 8 26 a0) (R.symmF u9); let u11 := R.transF2 (R.symm 8 26 a0) (R.symmF u0); let u12 := R.transF1 (R.symm 8 26 a0) (R.symmF u1); let u13 := R.transF1 (R.symm 8 26 a0) u6; let u14 := of_f (fun u_h => c21780 u_h u11 u10); let u15 := of_f (fun u_h => c21722 u_h u13 u12); R.transC (R.symm 5 14 u15) u14 u2
  exact let u0 := hm21452; let u1 := hm21453; let u2 := hm21508; let u3 := hm21523; let u4 := hm21541; let u5 := hm21557; let u6 := hm21610; let u7 := hm21645; let u8 := hm21661; let u9 := of_f (fun u_h => c21794 u_h); let u10 := R.transF1 (R.symm 20 35 u9) u4; let u11 := R.transF1 (R.symm 20 35 u9) u8; let u12 := R.transF1 (R.symm 20 35 u9) u0; let u13 := of_t (fun u_h => c21806 u_h); let u14 := of_f (fun u_h => c21757 u13 u_h u12); let u15 := R.transF1 (R.symm 8 35 u14) u1; let u16 := R.transF2 (R.symm 8 35 u14) (R.symmF u11); let u17 := R.transF1 (R.symm 8 35 u14) (R.symmF u3); let u18 := R.transF1 (R.symm 8 35 u14) u7; let u19 := of_f (fun u_h => c21737 u_h u15 u10); let u20 := of_f (fun u_h => c21746 u_h u16 u13); let u21 := of_f (fun u_h => c21676 u_h u18 u17); let u22 := R.transF1 (R.symm 6 26 u19) (R.symmF u2); R.transC (R.symm 5 25 u21) u20 u22

theorem bad24_183 : ¬ PathGood 2 4 (codeToTourney 9 8192) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 8192 c
  have hm21437 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm21450 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm21655 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21440 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21637 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm21662 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm21502 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm21441 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21555 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm21605 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm21474 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm21538 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm21446 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm21541 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm21632 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm21534 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm21466 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm21486 : R.eq 13 24 = false := R.symmF (hm2_of hnomono 7 3 5 rfl)
  have hm21558 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm21537 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm21483 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm21646 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm21649 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm21559 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21567 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm21603 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm21494 : R.eq 24 35 = false := R.symmF (hm2_of hnomono 8 7 3 rfl)
  have hm21630 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm21585 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm21425 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm21578 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21452 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm21651 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm21565 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21627 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm21445 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm21491 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm21617 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm21635 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21660 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21490 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm21560 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm21554 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm21583 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hr21448 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 12 = false → R.eq 27 20 = false → R.eq 27 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 8 7 6 5 2 rfl
  have hr21462 : R.eq 18 5 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 3 2 1 0 rfl
  have hr21495 : R.eq 24 5 = false → R.eq 24 2 = false → R.eq 24 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 3 2 1 0 rfl
  have hr21498 : R.eq 35 25 = false → R.eq 35 9 = false → R.eq 35 13 = false → R.eq 25 9 = false → R.eq 25 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 8 7 4 3 5 rfl
  have hr21503 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 1 = false → R.eq 18 5 = false → R.eq 18 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 7 6 3 2 0 rfl
  have hr21511 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr21516 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 14 = false → R.eq 27 20 = false → R.eq 27 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 8 7 6 5 4 rfl
  have hr21527 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 8 = false → R.eq 13 14 = false → R.eq 13 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 3 5 4 2 rfl
  have hr21549 : R.eq 25 8 = false → R.eq 25 2 = false → R.eq 25 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 4 2 1 0 rfl
  have hr21551 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 13 14 = false → R.eq 13 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 6 3 5 4 1 rfl
  have hr21566 : R.eq 35 27 = false → R.eq 35 19 = false → R.eq 35 9 = false → R.eq 27 19 = false → R.eq 27 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 8 7 6 4 3 rfl
  have hr21571 : R.eq 35 26 = false → R.eq 35 14 = false → R.eq 35 9 = false → R.eq 26 14 = false → R.eq 26 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 8 7 5 4 3 rfl
  have hr21574 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 7 6 3 5 4 rfl
  have hr21582 : R.eq 35 24 = false → R.eq 35 13 = false → R.eq 35 11 = false → R.eq 24 13 = false → R.eq 24 11 = false → R.eq 13 11 = false → False := hr4_of hnorain 8 7 3 5 1 rfl
  have hr21586 : R.eq 35 24 = false → R.eq 35 13 = false → R.eq 35 12 = false → R.eq 24 13 = false → R.eq 24 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 8 7 3 5 2 rfl
  have hr21587 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr21594 : R.eq 18 13 = false → R.eq 18 12 = false → R.eq 18 1 = false → R.eq 13 12 = false → R.eq 13 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 6 3 5 2 0 rfl
  have hr21604 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 7 = false → R.eq 13 14 = false → R.eq 13 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 3 5 4 1 rfl
  have hr21607 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have hr21608 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have hr21609 : R.eq 35 26 = false → R.eq 35 11 = false → R.eq 35 0 = false → R.eq 26 11 = false → R.eq 26 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 8 7 5 1 0 rfl
  have hr21626 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr21643 : R.eq 35 24 = false → R.eq 35 13 = false → R.eq 35 14 = false → R.eq 24 13 = false → R.eq 24 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 8 7 3 5 4 rfl
  have hr21647 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 13 14 = false → R.eq 13 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 6 3 5 4 2 rfl
  have hr21652 : R.eq 35 24 = false → R.eq 35 5 = false → R.eq 35 1 = false → R.eq 24 5 = false → R.eq 24 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 8 7 3 2 0 rfl
  have hr21488 : R.eq 9 13 = false → R.eq 9 11 = false → R.eq 9 0 = false → R.eq 13 11 = false → R.eq 13 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 4 3 5 1 0 rfl
  have hr21540 : R.eq 18 13 = false → R.eq 18 12 = false → R.eq 18 2 = false → R.eq 13 12 = false → R.eq 13 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 3 5 2 1 rfl
  have hr21439 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 6 4 2 0 rfl
  have hr21550 : R.eq 35 26 = false → R.eq 35 12 = false → R.eq 35 2 = false → R.eq 26 12 = false → R.eq 26 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 8 7 5 2 1 rfl
  have hr21543 : R.eq 25 9 = false → R.eq 25 13 = false → R.eq 25 11 = false → R.eq 9 13 = false → R.eq 9 11 = false → R.eq 13 11 = false → False := hr4_of hnorain 7 4 3 5 1 rfl
  have hr21463 : R.eq 25 9 = false → R.eq 25 13 = false → R.eq 25 12 = false → R.eq 9 13 = false → R.eq 9 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 7 4 3 5 2 rfl
  have hr21480 : R.eq 35 26 = false → R.eq 35 14 = false → R.eq 35 8 = false → R.eq 26 14 = false → R.eq 26 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 8 7 5 4 2 rfl
  have hr21471 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 12 = false → R.eq 18 13 = false → R.eq 18 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 7 6 3 5 2 rfl
  have hr21422 : R.eq 35 26 = false → R.eq 35 14 = false → R.eq 35 7 = false → R.eq 26 14 = false → R.eq 26 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 8 7 5 4 1 rfl
  have c21665 : R.eq 12 27 = false → R.eq 12 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21437; let u1 := hm21450; let u2 := hm21655; hr21448 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21673 : R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm21440; let u1 := hm21637; let u2 := hm21662; hr21462 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21682 : R.eq 0 5 = false → R.eq 0 24 = false → R.eq 2 24 = false → False := fun a0 a1 a2 => let u0 := hm21440; let u1 := hm21502; let u2 := hm21637; hr21495 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21685 : R.eq 9 35 = false → R.eq 13 25 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21441; let u1 := hm21555; let u2 := hm21605; hr21498 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c21687 : R.eq 1 18 = false → R.eq 1 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm21474; let u1 := hm21538; let u2 := hm21662; hr21503 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21691 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm21446; let u1 := hm21541; let u2 := hm21632; hr21511 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21694 : R.eq 14 27 = false → R.eq 14 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21437; let u1 := hm21534; let u2 := hm21655; hr21516 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21701 : R.eq 8 13 = false → R.eq 8 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm21466; let u1 := hm21486; let u2 := hm21558; hr21527 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c21713 : R.eq 0 8 = false → R.eq 0 25 = false → R.eq 2 25 = false → False := fun a0 a1 a2 => let u0 := hm21440; let u1 := hm21537; let u2 := hm21541; hr21549 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21714 : R.eq 7 13 = false → R.eq 7 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm21466; let u1 := hm21483; let u2 := hm21646; hr21551 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c21721 : R.eq 9 27 = false → R.eq 9 35 = false → R.eq 19 35 = false → False := fun a0 a1 a2 => let u0 := hm21446; let u1 := hm21649; let u2 := hm21655; hr21566 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21725 : R.eq 9 26 = false → R.eq 9 35 = false → R.eq 14 35 = false → False := fun a0 a1 a2 => let u0 := hm21559; let u1 := hm21567; let u2 := hm21603; hr21571 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21727 : R.eq 13 27 = false → R.eq 14 18 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm21466; let u1 := hm21538; let u2 := hm21646; hr21574 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c21731 : R.eq 11 24 = false → R.eq 11 35 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21486; let u1 := hm21494; let u2 := hm21630; hr21582 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21733 : R.eq 12 24 = false → R.eq 12 35 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21486; let u1 := hm21494; let u2 := hm21585; hr21586 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21734 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm21425; let u1 := hm21567; let u2 := hm21578; hr21587 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21739 : R.eq 1 13 = false → R.eq 1 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm21452; let u1 := hm21585; let u2 := hm21646; hr21594 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21745 : R.eq 7 13 = false → R.eq 7 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm21466; let u1 := hm21483; let u2 := hm21486; hr21604 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c21747 : R.eq 9 27 = false → R.eq 13 19 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm21446; let u1 := hm21605; let u2 := hm21649; hr21607 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c21748 : R.eq 0 18 = false → R.eq 0 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm21538; let u1 := hm21578; let u2 := hm21651; hr21608 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21749 : R.eq 0 26 = false → R.eq 0 35 = false → R.eq 11 35 = false → False := fun a0 a1 a2 => let u0 := hm21559; let u1 := hm21565; let u2 := hm21627; hr21609 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21758 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm21437; let u1 := hm21534; let u2 := hm21567; hr21626 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21769 : R.eq 13 35 = false → R.eq 14 24 = false → R.eq 14 35 = false → False := fun a0 a1 a2 => let u0 := hm21466; let u1 := hm21486; let u2 := hm21494; hr21643 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c21771 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm21466; let u1 := hm21558; let u2 := hm21646; hr21647 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c21774 : R.eq 1 24 = false → R.eq 1 35 = false → R.eq 5 35 = false → False := fun a0 a1 a2 => let u0 := hm21474; let u1 := hm21494; let u2 := hm21502; hr21652 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21783 : R.eq 14 18 = true → R.eq 0 5 = true → False := fun a0 a1 => let u0 := hm21445; let u1 := hm21651; let u2 := hm21662; let u3 := R.transF2 (R.symm 0 5 a1) u0; let u4 := R.transF1 a0 u2; let u5 := R.transF1 a0 u1; let u6 := of_f (fun u_h => c21734 u3 u_h u5); R.transC (R.symm 0 5 a1) u6 u4
  have c21784 : R.eq 14 35 = true → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21440; let u1 := hm21445; let u2 := hm21450; let u3 := hm21466; let u4 := hm21491; let u5 := hm21494; let u6 := hm21502; let u7 := hm21537; let u8 := hm21541; let u9 := hm21555; let u10 := hm21558; let u11 := hm21565; let u12 := hm21567; let u13 := hm21585; let u14 := hm21605; let u15 := hm21617; let u16 := hm21630; let u17 := hm21635; let u18 := hm21637; let u19 := hm21646; let u20 := hm21655; let u21 := hm21660; let u22 := R.transF2 (R.symm 14 35 a0) (R.symmF u20); let u23 := R.transF2 (R.symm 14 35 a0) (R.symmF u5); let u24 := R.transF1 (R.symm 14 35 a0) u3; let u25 := R.transF1 (R.symm 14 35 a0) u12; let u26 := of_f (fun u_h => c21685 u25 u_h u24); let u27 := R.transF1 u26 u7; let u28 := R.transF1 u26 u17; let u29 := of_f (fun u_h => c21701 u27 u_h u23); let u30 := of_f (fun u_h => c21745 u28 u_h u23); let u31 := R.transF1 (R.symm 8 24 u29) u8; let u32 := R.transF1 (R.symm 7 24 u30) u21; let u33 := of_f (fun u_h => c21682 u_h u32 u31); let u34 := of_t (fun u_h => c21783 u_h u33); let u35 := R.transF2 (R.symm 0 5 u33) u1; let u36 := of_f (fun u_h => c21727 u_h u34 u22); let u37 := of_f (fun u_h => c21771 u27 u_h u34); let u38 := R.transF1 (R.symm 8 18 u37) u8; let u39 := R.transF1 (R.symm 14 35 a0) (R.symmF u34); let u40 := R.transF1 (R.symm 13 27 u36) u14; let u41 := of_f (fun u_h => c21758 u_h u40 u22); let u42 := R.transF1 (R.symm 13 27 u36) u13; let u43 := of_f (fun u_h => c21665 u42 u_h a1); let u44 := R.transF2 (R.symm 12 35 u43) (R.symmF u39); let u45 := R.transF2 (R.symm 9 20 u41) (R.symmF u4); let u46 := R.symm 13 0 (r4_4 hr21488 u14 u45 (R.symmF u35) (R.symmF u16) (R.symmF u11)); let u47 := R.transF1 (R.symm 0 13 u46) (R.symmF u0); hr21540 (R.symmF u19) (R.symmF u44) (R.symmF u38) (R.symmF u13) (R.symmF u47) (R.symmF u15)
  have c21785 : R.eq 12 35 = true → R.eq 2 24 = false → R.eq 14 27 = true → False := fun a0 _ a2 => let u0 := hm21445; let u1 := hm21450; let u2 := hm21466; let u3 := hm21490; let u4 := hm21502; let u5 := hm21538; let u6 := hm21541; let u7 := hm21560; let u8 := hm21567; let u9 := hm21585; let u10 := hm21632; let u11 := hm21637; let u12 := hm21646; let u13 := hm21649; let u14 := hm21660; let u15 := hm21662; let u16 := R.transF1 (R.symm 12 35 a0) (R.symmF u1); let u17 := R.transF2 (R.symm 14 27 a2) (R.symmF u5); let u18 := R.transF1 (R.symm 14 27 a2) u2; let u19 := R.transF1 (R.symm 14 27 a2) u8; let u20 := of_t (fun u_h => c21784 u_h u16); let u21 := of_f (fun u_h => c21747 u19 u_h u18); let u22 := R.transF1 u21 u10; let u23 := R.transF1 u21 u7; let u24 := of_f (fun u_h => c21771 u22 u_h u17); let u25 := of_f (fun u_h => c21714 u23 u_h u17); let u26 := R.transF1 (R.symm 8 18 u24) u6; let u27 := R.transF1 (R.symm 7 18 u25) u14; let u28 := of_f (fun u_h => c21673 u_h u27 u26); let u29 := R.transF2 (R.symm 0 5 u28) u0; let u30 := R.transF1 (R.symm 12 35 a0) (R.symmF u9); let u31 := of_f (fun u_h => c21769 u30 u_h u20); let u32 := R.transF1 u31 u3; let u33 := of_f (fun u_h => c21734 u29 u_h u32); let u34 := R.transF2 (R.symm 0 5 u28) u4; R.transC u33 u31 u34
  have c21786 : R.eq 2 24 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21440; let u1 := hm21445; let u2 := hm21446; let u3 := hm21450; let u4 := hm21452; let u5 := hm21466; let u6 := hm21486; let u7 := hm21534; let u8 := hm21538; let u9 := hm21541; let u10 := hm21554; let u11 := hm21558; let u12 := hm21560; let u13 := hm21565; let u14 := hm21567; let u15 := hm21603; let u16 := hm21605; let u17 := hm21617; let u18 := hm21627; let u19 := hm21630; let u20 := hm21632; let u21 := hm21637; let u22 := hm21646; let u23 := hm21649; let u24 := hm21655; let u25 := hm21660; let u26 := hm21662; let u27 := of_t (fun u_h => c21784 u_h a1); let u28 := of_f (fun u_h => c21694 u_h u27 a1); let u29 := R.transF2 (R.symm 14 27 u28) (R.symmF u8); let u30 := R.transF1 (R.symm 14 27 u28) u11; let u31 := R.transF1 (R.symm 14 27 u28) u5; let u32 := R.transF1 (R.symm 14 27 u28) u14; let u33 := of_f (fun u_h => c21747 u32 u_h u31); let u34 := R.transF1 u33 u12; let u35 := of_f (fun u_h => c21714 u34 u_h u29); let u36 := R.transF1 (R.symm 7 18 u35) u25; let u37 := of_t (fun u_h => c21785 u_h a0 u28); let u38 := R.transF1 u33 u20; let u39 := R.transF2 u33 u6; let u40 := of_f (fun u_h => c21665 u_h u37 a1); let u41 := of_f (fun u_h => c21771 u38 u_h u29); let u42 := R.transF1 (R.symm 12 27 u40) u4; let u43 := R.transF1 (R.symm 12 27 u40) u17; let u44 := of_f (fun u_h => c21691 u_h u43 u30); let u45 := R.trans 2 19 13 u44 (R.symm 13 19 u33); let u46 := R.transF2 (R.symm 12 27 u40) (R.symmF u8); let u47 := R.transF1 (R.symm 8 18 u41) u10; let u48 := R.transF1 (R.symm 8 18 u41) u9; let u49 := of_f (fun u_h => c21673 u_h u36 u48); let u50 := R.transF2 (R.symm 0 5 u49) u1; let u51 := R.symm 19 1 (r4_4 hr21439 (R.symmF u2) (R.symmF u30) (R.symmF u42) (R.symmF u20) (R.symmF u10)); let u52 := R.transF1 (R.symm 2 13 u45) u0; let u53 := of_f (fun u_h => c21687 u47 u42 u_h); let u54 := of_f (fun u_h => c21739 u_h u47 u46); let u55 := R.transF2 (R.symm 1 19 u51) u39; let u56 := r4_1 hr21488 u16 (R.symmF u50) (R.symmF u19) (R.symmF u52) (R.symmF u13); let u57 := R.transF2 (R.symm 9 11 u56) u18; let u58 := of_f (fun u_h => c21725 u57 u_h u27); let u59 := R.transF1 (R.symm 9 35 u58) (R.symmF u16); let u60 := R.transF2 (R.symm 5 27 u53) u24; let u61 := R.transF2 (R.symm 1 13 u54) u59; c21774 u55 u61 u60
  have c21787 : R.eq 14 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21440; let u1 := hm21466; let u2 := hm21486; let u3 := hm21490; let u4 := hm21534; let u5 := hm21538; let u6 := hm21541; let u7 := hm21558; let u8 := hm21560; let u9 := hm21567; let u10 := hm21632; let u11 := hm21646; let u12 := hm21649; let u13 := hm21651; let u14 := hm21655; let u15 := hm21660; let u16 := of_f (fun u_h => c21694 u_h a0 a1); let u17 := of_f (fun u_h => c21786 u_h a1); let u18 := R.transF2 (R.symm 14 27 u16) (R.symmF u5); let u19 := R.transF1 (R.symm 14 27 u16) u7; let u20 := R.transF1 (R.symm 14 27 u16) u1; let u21 := R.transF1 (R.symm 14 27 u16) u9; let u22 := R.transF2 (R.symm 2 24 u17) (R.symmF u2); let u23 := R.transF2 (R.symm 2 24 u17) (R.symmF u3); let u24 := of_f (fun u_h => c21747 u21 u_h u20); let u25 := R.transF1 (R.symm 13 19 u24) u22; let u26 := R.transF1 u24 u8; let u27 := of_f (fun u_h => c21691 u25 u_h u19); let u28 := of_f (fun u_h => c21714 u26 u_h u18); let u29 := R.transF1 (R.symm 2 27 u27) u0; let u30 := R.transF1 (R.symm 2 27 u27) (R.symmF u23); let u31 := R.transF1 (R.symm 7 18 u28) u15; c21748 u31 u29 u30
  have c21788 : R.eq 20 35 = false → False := fun a0 => let u0 := of_t (fun u_h => c21784 u_h a0); c21787 u0 a0
  have c21799 : R.eq 2 24 = true → False := fun a0 => let u0 := hm21440; let u1 := hm21441; let u2 := hm21450; let u3 := hm21491; let u4 := hm21494; let u5 := hm21534; let u6 := hm21538; let u7 := hm21555; let u8 := hm21558; let u9 := hm21559; let u10 := hm21565; let u11 := hm21567; let u12 := hm21583; let u13 := hm21585; let u14 := hm21603; let u15 := hm21605; let u16 := hm21617; let u17 := hm21627; let u18 := hm21630; let u19 := hm21632; let u20 := hm21637; let u21 := hm21646; let u22 := hm21649; let u23 := hm21655; let u24 := hm21662; let u25 := of_f (fun u_h => c21788 u_h); let u26 := R.transF1 (R.symm 20 35 u25) u5; let u27 := R.transF1 (R.symm 20 35 u25) u2; let u28 := R.transF1 (R.symm 20 35 u25) u3; let u29 := R.transF2 (R.symm 2 24 a0) u4; let u30 := R.transF1 (R.symm 2 24 a0) (R.symmF u16); let u31 := R.symm 26 2 (r4_4 hr21550 (R.symmF u9) (R.symmF u27) (R.symmF u29) (R.symmF u12) (R.symmF u16)); let u32 := of_f (fun u_h => c21733 u30 u27 u_h); let u33 := R.transF2 (R.symm 13 35 u32) (R.symmF u23); let u34 := R.transF2 (R.symm 13 35 u32) (R.symmF u1); let u35 := R.transF1 (R.symm 13 35 u32) u15; let u36 := of_f (fun u_h => c21725 u_h u35 u26); let u37 := R.transF2 (R.symm 9 26 u36) (R.symmF u17); let u38 := R.transF2 (R.symm 9 26 u36) (R.symmF u12); let u39 := R.symm 25 11 (r4_2 hr21543 (R.symmF u7) (R.symmF u34) u15 u37 (R.symmF u18)); let u40 := R.symm 25 12 (r4_2 hr21463 (R.symmF u7) (R.symmF u34) u15 u38 (R.symmF u13)); let u41 := R.transF1 (R.symm 11 25 u39) u10; let u42 := R.transF1 (R.symm 12 25 u40) u16; let u43 := of_f (fun u_h => c21713 u_h u41 u42); let u44 := R.transF1 (R.symm 2 26 u31) u0; let u45 := of_f (fun u_h => c21749 u44 u_h u28); let u46 := R.transF2 u43 u44; let u47 := R.transF2 (R.symm 0 35 u45) (R.symmF u26); let u48 := R.symm 35 8 (r4_2 hr21480 (R.symmF u9) (R.symmF u26) (R.symmF u14) (R.symmF u46) (R.symmF u8)); let u49 := R.transF1 (R.symm 8 35 u48) (R.symmF u19); let u50 := of_f (fun u_h => c21721 u_h u35 u49); let u51 := R.transF1 (R.symm 9 27 u50) (R.symmF u11); let u52 := R.transF1 (R.symm 9 27 u50) (R.symmF u38); let u53 := of_f (fun u_h => c21727 u33 u_h u51); let u54 := R.symm 18 12 (r4_4 hr21471 (R.symmF u6) (R.symmF u33) (R.symmF u52) (R.symmF u21) (R.symmF u13)); let u55 := R.transF1 (R.symm 14 18 u53) u47; let u56 := of_t (fun u_h => c21783 u53 u_h); let u57 := R.transF1 (R.symm 12 18 u54) u16; c21673 u56 u55 u57
  have c21800 : R.eq 13 35 = true → R.eq 14 27 = true → False := fun a0 a1 => let u0 := hm21441; let u1 := hm21483; let u2 := hm21534; let u3 := hm21555; let u4 := hm21558; let u5 := hm21559; let u6 := hm21560; let u7 := hm21565; let u8 := hm21567; let u9 := hm21583; let u10 := hm21585; let u11 := hm21603; let u12 := hm21605; let u13 := hm21617; let u14 := hm21627; let u15 := hm21630; let u16 := hm21632; let u17 := hm21649; let u18 := hm21655; let u19 := hm21660; let u20 := of_f (fun u_h => c21788 u_h); let u21 := R.transF1 (R.symm 20 35 u20) u2; let u22 := R.transF1 (R.symm 13 35 a0) u12; let u23 := of_f (fun u_h => c21725 u_h u22 u21); let u24 := R.transF2 (R.symm 9 26 u23) (R.symmF u9); let u25 := R.transF2 (R.symm 13 35 a0) (R.symmF u0); let u26 := R.transF1 (R.symm 14 27 a1) u8; let u27 := of_f (fun u_h => c21721 u26 u22 u_h); let u28 := R.transF2 (R.symm 9 26 u23) (R.symmF u14); let u29 := R.symm 25 12 (r4_2 hr21463 (R.symmF u3) (R.symmF u25) u12 u24 (R.symmF u10)); let u30 := R.transF1 (R.symm 19 35 u27) u6; let u31 := R.transF1 (R.symm 19 35 u27) u16; let u32 := R.symm 25 11 (r4_2 hr21543 (R.symmF u3) (R.symmF u25) u12 u28 (R.symmF u15)); let u33 := R.transF1 (R.symm 12 25 u29) u13; let u34 := R.symm 26 7 (r4_4 hr21422 (R.symmF u5) (R.symmF u21) (R.symmF u30) (R.symmF u11) (R.symmF u1)); let u35 := R.symm 26 8 (r4_4 hr21480 (R.symmF u5) (R.symmF u21) (R.symmF u31) (R.symmF u11) (R.symmF u4)); let u36 := R.transF1 (R.symm 11 25 u32) u7; let u37 := R.transF1 (R.symm 7 26 u34) u19; let u38 := R.transF1 u35 u37; c21713 u38 u36 u33
  have c21801 : R.eq 14 27 = true → False := fun a0 => let u0 := hm21445; let u1 := hm21490; let u2 := hm21491; let u3 := hm21502; let u4 := hm21534; let u5 := hm21565; let u6 := hm21603; let u7 := hm21627; let u8 := hm21630; let u9 := hm21637; let u10 := of_f (fun u_h => c21788 u_h); let u11 := R.transF1 (R.symm 20 35 u10) u4; let u12 := R.transF1 (R.symm 20 35 u10) u2; let u13 := of_t (fun u_h => c21799 u_h); let u14 := of_t (fun u_h => c21800 u_h a0); let u15 := of_f (fun u_h => c21769 u14 u_h u11); let u16 := R.transF1 u15 u1; let u17 := of_f (fun u_h => c21731 u_h u12 u14); let u18 := R.transF1 (R.symm 11 24 u17) u5; let u19 := of_f (fun u_h => c21682 u_h u18 u13); let u20 := R.transF2 (R.symm 0 5 u19) u0; let u21 := of_f (fun u_h => c21734 u20 u_h u16); let u22 := R.transF2 (R.symm 0 14 u21) u11; let u23 := R.transF2 (R.symm 0 14 u21) u6; c21749 u23 u22 u12
  have c21802 : R.eq 0 14 = true → False := fun a0 => let u0 := hm21491; let u1 := hm21534; let u2 := hm21603; let u3 := hm21627; let u4 := of_f (fun u_h => c21788 u_h); let u5 := R.transF1 (R.symm 20 35 u4) u1; let u6 := R.transF1 (R.symm 20 35 u4) u0; let u7 := R.transF2 (R.symm 0 14 a0) u5; let u8 := R.transF2 (R.symm 0 14 a0) u2; c21749 u8 u7 u6
  have c21803 : R.eq 14 24 = true → False := fun a0 => let u0 := hm21445; let u1 := hm21490; let u2 := hm21502; let u3 := hm21637; let u4 := of_t (fun u_h => c21799 u_h); let u5 := of_t (fun u_h => c21802 u_h); let u6 := R.transF1 (R.symm 14 24 a0) u5; let u7 := R.transF1 a0 u1; let u8 := of_f (fun u_h => c21682 u_h u6 u4); let u9 := of_f (fun u_h => c21734 u_h u5 u7); R.transC (R.symm 0 5 u8) u9 u0
  exact let u0 := hm21534; let u1 := hm21538; let u2 := hm21583; let u3 := hm21585; let u4 := hm21603; let u5 := hm21605; let u6 := hm21617; let u7 := hm21637; let u8 := hm21646; let u9 := hm21655; let u10 := hm21662; let u11 := of_f (fun u_h => c21788 u_h); let u12 := R.transF1 (R.symm 20 35 u11) u0; let u13 := of_t (fun u_h => c21801 u_h); let u14 := of_t (fun u_h => c21802 u_h); let u15 := of_t (fun u_h => c21803 u_h); let u16 := of_f (fun u_h => c21769 u_h u15 u12); let u17 := R.transF2 (R.symm 13 35 u16) (R.symmF u9); let u18 := R.trans 13 35 20 u16 (R.symm 20 35 u11); let u19 := R.transF1 (R.symm 13 35 u16) u5; let u20 := of_f (fun u_h => c21727 u17 u_h u13); let u21 := R.transF1 (R.symm 13 20 u18) u5; let u22 := of_f (fun u_h => c21725 u_h u19 u12); let u23 := R.transF1 (R.symm 14 18 u20) u14; let u24 := of_t (fun u_h => c21783 u20 u_h); let u25 := of_f (fun u_h => c21758 u21 u_h u13); let u26 := R.transF2 (R.symm 9 26 u22) (R.symmF u2); let u27 := of_f (fun u_h => c21673 u24 u23 u_h); let u28 := R.transF1 (R.symm 9 27 u25) (R.symmF u26); let u29 := R.transF1 (R.symm 2 18 u27) (R.symmF u6); hr21471 (R.symmF u1) (R.symmF u17) (R.symmF u28) (R.symmF u8) (R.symmF u29) (R.symmF u3)

theorem bad24_184 : ¬ PathGood 2 4 (codeToTourney 9 8224) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 8224 c
  have hm21442 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21551 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm21663 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm21447 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm21679 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm21438 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm21452 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm21688 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21427 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm21443 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21566 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm21626 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm21529 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm21578 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21659 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm21469 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm21488 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm21678 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm21496 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm21501 : R.eq 24 35 = false := R.symmF (hm2_of hnomono 8 7 3 rfl)
  have hm21596 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21492 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm21590 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm21498 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm21602 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm21570 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21583 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm21624 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm21491 : R.eq 13 24 = false := R.symmF (hm2_of hnomono 7 3 5 rfl)
  have hm21604 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm21470 : R.eq 5 23 = false := R.symmF (hm2_of hnomono 7 2 3 rfl)
  have hm21607 : R.eq 23 35 = false := R.symmF (hm2_of hnomono 8 7 2 rfl)
  have hm21667 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21693 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21545 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm21541 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm21609 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm21525 : R.eq 20 34 = false := R.symmF (hm2_of hnomono 8 6 5 rfl)
  have hm21527 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm21694 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm21569 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm21507 : R.eq 17 34 = false := R.symmF (hm2_of hnomono 8 6 2 rfl)
  have hm21647 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm21436 : R.eq 18 34 = false := R.symmF (hm2_of hnomono 8 6 3 rfl)
  have hm21546 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm21600 : R.eq 19 34 = false := R.symmF (hm2_of hnomono 8 6 4 rfl)
  have hm21682 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm21572 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm21640 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm21655 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm21684 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm21431 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm21497 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hr21444 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 4 2 1 0 rfl
  have hr21449 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 7 6 4 2 3 rfl
  have hr21450 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 12 = false → R.eq 27 20 = false → R.eq 27 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 8 7 6 5 2 rfl
  have hr21460 : R.eq 35 25 = false → R.eq 35 9 = false → R.eq 35 4 = false → R.eq 25 9 = false → R.eq 25 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 8 7 4 3 1 rfl
  have hr21504 : R.eq 35 25 = false → R.eq 35 9 = false → R.eq 35 13 = false → R.eq 25 9 = false → R.eq 25 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 8 7 4 3 5 rfl
  have hr21532 : R.eq 5 13 = false → R.eq 5 11 = false → R.eq 5 0 = false → R.eq 13 11 = false → R.eq 13 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 2 3 5 1 0 rfl
  have hr21562 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 13 14 = false → R.eq 13 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 6 3 5 4 1 rfl
  have hr21573 : R.eq 35 24 = false → R.eq 35 4 = false → R.eq 35 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 8 7 3 1 0 rfl
  have hr21574 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 3 = false → R.eq 12 5 = false → R.eq 12 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 5 2 3 0 rfl
  have hr21576 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 5 2 3 1 rfl
  have hr21581 : R.eq 26 12 = false → R.eq 26 5 = false → R.eq 26 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 7 5 2 3 1 rfl
  have hr21589 : R.eq 35 26 = false → R.eq 35 14 = false → R.eq 35 9 = false → R.eq 26 14 = false → R.eq 26 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 8 7 5 4 3 rfl
  have hr21605 : R.eq 35 24 = false → R.eq 35 13 = false → R.eq 35 12 = false → R.eq 24 13 = false → R.eq 24 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 8 7 3 5 2 rfl
  have hr21637 : R.eq 35 23 = false → R.eq 35 5 = false → R.eq 35 13 = false → R.eq 23 5 = false → R.eq 23 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 8 7 2 3 5 rfl
  have hr21639 : R.eq 35 25 = false → R.eq 35 7 = false → R.eq 35 0 = false → R.eq 25 7 = false → R.eq 25 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 8 7 4 1 0 rfl
  have hr21645 : R.eq 25 8 = false → R.eq 25 5 = false → R.eq 25 13 = false → R.eq 8 5 = false → R.eq 8 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 7 4 2 3 5 rfl
  have hr21648 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 6 5 2 3 rfl
  have hr21656 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr21657 : R.eq 35 23 = false → R.eq 35 2 = false → R.eq 35 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 8 7 2 1 0 rfl
  have hr21660 : R.eq 34 20 = false → R.eq 34 12 = false → R.eq 34 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 8 6 5 2 3 rfl
  have hr21672 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 2 = false → R.eq 27 17 = false → R.eq 27 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 8 7 6 2 1 rfl
  have hr21675 : R.eq 35 24 = false → R.eq 35 13 = false → R.eq 35 14 = false → R.eq 24 13 = false → R.eq 24 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 8 7 3 5 4 rfl
  have hr21680 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 13 14 = false → R.eq 13 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 6 3 5 4 2 rfl
  have hr21520 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 13 = false → R.eq 17 5 = false → R.eq 17 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 7 6 2 3 5 rfl
  have hr21474 : R.eq 35 27 = false → R.eq 35 18 = false → R.eq 35 13 = false → R.eq 27 18 = false → R.eq 27 13 = false → R.eq 18 13 = false → False := hr4_of hnorain 8 7 6 3 5 rfl
  have hr21568 : R.eq 34 19 = false → R.eq 34 9 = false → R.eq 34 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 8 6 4 3 5 rfl
  have hr21429 : R.eq 35 25 = false → R.eq 35 8 = false → R.eq 35 5 = false → R.eq 25 8 = false → R.eq 25 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 8 7 4 2 3 rfl
  have hr21475 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 12 = false → R.eq 18 13 = false → R.eq 18 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 7 6 3 5 2 rfl
  have hr21459 : R.eq 35 23 = false → R.eq 35 5 = false → R.eq 35 3 = false → R.eq 23 5 = false → R.eq 23 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 8 7 2 3 0 rfl
  have hr21616 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 11 = false → R.eq 9 13 = false → R.eq 9 11 = false → R.eq 13 11 = false → False := hr4_of hnorain 6 4 3 5 1 rfl
  have hr21421 : R.eq 35 26 = false → R.eq 35 12 = false → R.eq 35 5 = false → R.eq 26 12 = false → R.eq 26 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 8 7 5 2 3 rfl
  have hr21598 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 12 = false → R.eq 9 13 = false → R.eq 9 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 6 4 3 5 2 rfl
  have hr21446 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 5 = false → R.eq 27 17 = false → R.eq 27 5 = false → R.eq 17 5 = false → False := hr4_of hnorain 8 7 6 2 3 rfl
  have hr21439 : R.eq 34 19 = false → R.eq 34 8 = false → R.eq 34 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 8 6 4 2 3 rfl
  have c21695 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21551; let u2 := hm21663; hr21444 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21696 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm21447; let u1 := hm21663; let u2 := hm21679; hr21449 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21697 : R.eq 12 27 = false → R.eq 12 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21438; let u1 := hm21452; let u2 := hm21688; hr21450 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21701 : R.eq 4 25 = false → R.eq 4 35 = false → R.eq 9 35 = false → False := fun a0 a1 a2 => let u0 := hm21427; let u1 := hm21443; let u2 := hm21566; hr21460 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21712 : R.eq 9 35 = false → R.eq 13 25 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21443; let u1 := hm21566; let u2 := hm21626; hr21504 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c21728 : R.eq 0 5 = false → R.eq 0 13 = false → R.eq 5 11 = false → False := fun a0 a1 a2 => let u0 := hm21529; let u1 := hm21578; let u2 := hm21659; hr21532 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c21744 : R.eq 7 13 = false → R.eq 7 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm21469; let u1 := hm21488; let u2 := hm21678; hr21562 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c21748 : R.eq 0 24 = false → R.eq 0 35 = false → R.eq 4 35 = false → False := fun a0 a1 a2 => let u0 := hm21496; let u1 := hm21501; let u2 := hm21596; hr21573 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21749 : R.eq 3 12 = false → R.eq 3 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm21452; let u1 := hm21492; let u2 := hm21590; hr21574 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21750 : R.eq 4 12 = false → R.eq 4 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm21452; let u1 := hm21492; let u2 := hm21498; hr21576 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21754 : R.eq 4 12 = false → R.eq 4 26 = false → R.eq 5 26 = false → False := fun a0 a1 a2 => let u0 := hm21492; let u1 := hm21498; let u2 := hm21602; hr21581 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21761 : R.eq 9 26 = false → R.eq 9 35 = false → R.eq 14 35 = false → False := fun a0 a1 a2 => let u0 := hm21570; let u1 := hm21583; let u2 := hm21624; hr21589 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21769 : R.eq 12 24 = false → R.eq 12 35 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21491; let u1 := hm21501; let u2 := hm21604; hr21605 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21791 : R.eq 5 35 = false → R.eq 13 23 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21470; let u1 := hm21529; let u2 := hm21607; hr21637 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c21793 : R.eq 0 25 = false → R.eq 0 35 = false → R.eq 7 35 = false → False := fun a0 a1 a2 => let u0 := hm21443; let u1 := hm21667; let u2 := hm21693; hr21639 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21797 : R.eq 5 25 = false → R.eq 8 13 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm21529; let u1 := hm21545; let u2 := hm21679; hr21645 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) a1 u0
  have c21798 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm21438; let u1 := hm21452; let u2 := hm21492; hr21648 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21803 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm21438; let u1 := hm21541; let u2 := hm21583; hr21656 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21804 : R.eq 0 23 = false → R.eq 0 35 = false → R.eq 2 35 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21607; let u2 := hm21609; hr21657 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21806 : R.eq 5 20 = false → R.eq 5 34 = false → R.eq 12 34 = false → False := fun a0 a1 a2 => let u0 := hm21452; let u1 := hm21492; let u2 := hm21525; hr21660 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21816 : R.eq 2 27 = false → R.eq 2 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21527; let u1 := hm21688; let u2 := hm21694; hr21672 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21818 : R.eq 13 35 = false → R.eq 14 24 = false → R.eq 14 35 = false → False := fun a0 a1 a2 => let u0 := hm21469; let u1 := hm21491; let u2 := hm21501; hr21675 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c21821 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm21469; let u1 := hm21569; let u2 := hm21678; hr21680 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c21831 : R.eq 13 34 = true → R.eq 27 34 = false → False := fun a0 a1 => let u0 := hm21438; let u1 := hm21507; let u2 := hm21529; let u3 := hm21604; let u4 := hm21647; let u5 := hm21694; let u6 := R.transF1 (R.symm 13 34 a0) u2; let u7 := R.transF2 (R.symm 13 34 a0) (R.symmF u1); let u8 := R.transF1 (R.symm 13 34 a0) u3; let u9 := R.transF2 (R.symm 13 34 a0) (R.symmF a1); let u10 := R.symm 27 5 (r4_1 hr21520 (R.symmF u5) (R.symmF u9) (R.symmF u4) (R.symmF u7) u2); let u11 := R.transF2 (R.symm 5 27 u10) (R.symmF u0); c21806 u11 u6 u8
  have c21832 : R.eq 34 35 = true → False := fun a0 => let u0 := hm21436; let u1 := hm21447; let u2 := hm21469; let u3 := hm21525; let u4 := hm21546; let u5 := hm21600; let u6 := hm21626; let u7 := hm21678; let u8 := hm21682; let u9 := hm21688; let u10 := R.transF1 a0 u9; let u11 := R.transF1 (R.symm 34 35 a0) u0; let u12 := of_t (fun u_h => c21831 u_h u10); let u13 := R.transF1 (R.symm 34 35 a0) u12; let u14 := R.symm 27 13 (r4_4 hr21474 (R.symmF u9) (R.symmF u11) (R.symmF u13) (R.symmF u4) (R.symmF u7)); let u15 := R.transF2 (R.symm 13 27 u14) (R.symmF u1); let u16 := R.transF1 (R.symm 13 27 u14) (R.symmF u2); let u17 := R.transF1 (R.symm 13 27 u14) u6; let u18 := R.symm 34 9 (r4_1 hr21568 (R.symmF u5) (R.symmF u12) (R.symmF u8) (R.symmF u15) u6); let u19 := of_f (fun u_h => c21803 u_h u17 u16); R.transC (R.symm 9 20 u19) u18 u3
  have c21833 : R.eq 13 27 = true → R.eq 13 34 = false → False := fun a0 a1 => let u0 := hm21447; let u1 := hm21469; let u2 := hm21525; let u3 := hm21600; let u4 := hm21626; let u5 := hm21682; let u6 := R.transF2 (R.symm 13 27 a0) (R.symmF u0); let u7 := R.transF1 (R.symm 13 27 a0) (R.symmF u1); let u8 := R.transF1 (R.symm 13 27 a0) u4; let u9 := of_f (fun u_h => c21803 u_h u8 u7); let u10 := R.symm 34 9 (r4_1 hr21568 (R.symmF u3) (R.symmF a1) (R.symmF u5) (R.symmF u6) u4); R.transC (R.symm 9 20 u9) u10 u2
  have c21835 : R.eq 9 35 = false → R.eq 5 35 = false → R.eq 9 26 = false → R.eq 13 35 = false → False := fun a0 a1 a2 a3 => let u0 := hm21443; let u1 := hm21529; let u2 := hm21545; let u3 := hm21566; let u4 := hm21569; let u5 := hm21624; let u6 := hm21626; let u7 := hm21679; let u8 := of_f (fun u_h => c21761 a2 a0 u_h); let u9 := of_f (fun u_h => c21712 a0 u_h a3); let u10 := R.transF1 (R.symm 14 35 u8) u4; let u11 := R.symm 25 5 (r4_4 hr21429 (R.symmF u0) (R.symmF u10) (R.symmF a1) (R.symmF u2) (R.symmF u7)); R.transC u11 (R.symm 13 25 u9) u1
  have c21836 : R.eq 20 35 = false → R.eq 0 3 = false → R.eq 3 12 = false → R.eq 3 20 = true → R.eq 5 35 = false → R.eq 12 27 = false → False := fun a0 a1 _ a3 a4 a5 => let u0 := hm21427; let u1 := hm21447; let u2 := hm21452; let u3 := hm21470; let u4 := hm21529; let u5 := hm21546; let u6 := hm21572; let u7 := hm21578; let u8 := hm21583; let u9 := hm21590; let u10 := hm21602; let u11 := hm21604; let u12 := hm21607; let u13 := hm21626; let u14 := hm21640; let u15 := hm21655; let u16 := hm21659; let u17 := hm21678; let u18 := hm21682; let u19 := hm21684; let u20 := hm21688; let u21 := hm21693; let u22 := of_f (fun u_h => c21697 a5 u_h a0); let u23 := R.transF1 (R.symm 12 35 u22) (R.symmF u11); let u24 := R.transF2 (R.symm 3 20 a3) a0; let u25 := R.transF1 (R.symm 3 20 a3) (R.symmF u9); let u26 := of_f (fun u_h => c21798 u25 u_h a5); let u27 := R.transF1 (R.symm 5 27 u26) (R.symmF u4); let u28 := R.symm 18 12 (r4_4 hr21475 (R.symmF u5) (R.symmF u27) (R.symmF a5) (R.symmF u17) (R.symmF u11)); let u29 := R.symm 35 18 (r4_1 hr21474 (R.symmF u20) (R.symmF u23) (R.symmF u5) (R.symmF u27) (R.symmF u17)); let u30 := R.transF1 u28 u19; let u31 := R.transF1 (R.symm 12 35 u22) u14; let u32 := of_f (fun u_h => c21791 a4 u_h u23); let u33 := R.symm 23 3 (r4_4 hr21459 (R.symmF u12) (R.symmF a4) (R.symmF u24) (R.symmF u3) (R.symmF u9)); let u34 := R.transF2 (R.symm 5 27 u26) (R.symmF u1); let u35 := R.transF1 (R.symm 3 23 u33) a1; let u36 := of_f (fun u_h => c21804 u35 u_h u31); let u37 := R.transF1 u32 u35; let u38 := R.transF1 (R.symm 0 35 u36) (R.symmF u21); let u39 := R.transF1 (R.symm 0 35 u36) (R.symmF u7); let u40 := R.transF2 (R.symm 0 35 u36) (R.symmF a4); let u41 := of_f (fun u_h => c21728 u40 u37 u_h); let u42 := R.transF1 u29 u38; let u43 := R.transF2 (R.symm 5 11 u41) u15; let u44 := R.transF2 u41 u34; let u45 := of_f (fun u_h => c21754 u30 u_h u43); let u46 := R.transF1 (R.symm 4 26 u45) (R.symmF u0); let u47 := of_f (fun u_h => c21835 u_h a4 u46 u23); let u48 := R.transF1 (R.symm 9 35 u47) (R.symmF u8); let u49 := R.transF1 u29 u48; let u50 := R.transF2 (R.symm 9 35 u47) (R.symmF u39); let u51 := R.symm 19 13 (r4_1 hr21616 (R.symmF u18) (R.symmF u44) u13 u50 (R.symmF u16)); let u52 := of_f (fun u_h => c21744 u_h u42 u49); R.transC u52 u51 u6
  have c21837 : R.eq 5 27 = true → R.eq 13 27 = false → False := fun a0 a1 => let u0 := hm21431; let u1 := hm21438; let u2 := hm21443; let u3 := hm21452; let u4 := hm21492; let u5 := hm21541; let u6 := hm21545; let u7 := hm21546; let u8 := hm21551; let u9 := hm21566; let u10 := hm21570; let u11 := hm21578; let u12 := hm21590; let u13 := hm21596; let u14 := hm21602; let u15 := hm21604; let u16 := hm21624; let u17 := hm21626; let u18 := hm21640; let u19 := hm21655; let u20 := hm21659; let u21 := hm21663; let u22 := hm21678; let u23 := hm21679; let u24 := hm21682; let u25 := hm21684; let u26 := hm21688; let u27 := R.transF2 (R.symm 5 27 a0) u26; let u28 := R.transF2 (R.symm 5 27 a0) (R.symmF u1); let u29 := R.transF1 (R.symm 5 27 a0) (R.symmF u4); let u30 := R.symm 18 12 (r4_4 hr21475 (R.symmF u7) (R.symmF a1) (R.symmF u29) (R.symmF u22) (R.symmF u15)); let u31 := R.transF1 u30 u0; let u32 := R.transF2 u30 u3; let u33 := R.transF1 u30 u25; let u34 := of_f (fun u_h => c21749 u31 u_h u28); let u35 := of_f (fun u_h => c21750 u33 u_h u28); let u36 := R.transF1 (R.symm 4 20 u35) u13; let u37 := R.transF1 u34 u36; let u38 := of_f (fun u_h => c21836 u_h u37 u31 u34 u27 u29); let u39 := R.transF1 (R.symm 20 35 u38) u5; let u40 := R.transF1 (R.symm 20 35 u38) u36; let u41 := R.transF1 (R.symm 20 35 u38) u32; let u42 := R.symm 35 13 (r4_2 hr21474 (R.symmF u26) (R.symmF u41) (R.symmF u7) (R.symmF a1) (R.symmF u22)); let u43 := R.transF1 (R.symm 13 35 u42) u17; let u44 := R.transF1 (R.symm 13 35 u42) u15; let u45 := of_f (fun u_h => c21761 u_h u43 u39); let u46 := R.symm 26 5 (r4_4 hr21421 (R.symmF u10) (R.symmF u44) (R.symmF u27) (R.symmF u14) (R.symmF u4)); let u47 := R.transF1 (R.symm 9 26 u45) (R.symmF u9); let u48 := R.transF2 (R.symm 5 26 u46) (R.symmF u47); let u49 := R.symm 35 8 (r4_1 hr21429 (R.symmF u2) (R.symmF u27) (R.symmF u6) (R.symmF u48) (R.symmF u23)); let u50 := R.transF1 u49 u40; let u51 := R.transF2 (R.symm 13 35 u42) (R.symmF u2); let u52 := R.transF2 (R.symm 9 26 u45) (R.symmF u14); let u53 := R.transF2 (R.symm 9 26 u45) (R.symmF u19); let u54 := of_f (fun u_h => c21797 u48 u_h u51); let u55 := R.transF2 u54 u21; let u56 := R.symm 19 12 (r4_2 hr21598 (R.symmF u24) (R.symmF u55) u17 u52 (R.symmF u15)); let u57 := R.symm 19 11 (r4_2 hr21616 (R.symmF u24) (R.symmF u55) u17 u53 (R.symmF u20)); let u58 := R.transF1 (R.symm 12 19 u56) u18; let u59 := R.transF1 (R.symm 11 19 u57) u11; c21695 u50 u59 u58
  have c21838 : R.eq 5 35 = false → R.eq 13 27 = false → False := fun a0 a1 => let u0 := hm21443; let u1 := hm21469; let u2 := hm21492; let u3 := hm21529; let u4 := hm21545; let u5 := hm21566; let u6 := hm21570; let u7 := hm21602; let u8 := hm21604; let u9 := hm21624; let u10 := hm21626; let u11 := hm21647; let u12 := hm21663; let u13 := hm21679; let u14 := hm21682; let u15 := hm21688; let u16 := hm21694; let u17 := of_t (fun u_h => c21837 u_h a1); let u18 := R.symm 35 17 (r4_1 hr21446 (R.symmF u15) (R.symmF a0) (R.symmF u16) (R.symmF u17) (R.symmF u11)); let u19 := R.symm 17 13 (r4_4 hr21520 (R.symmF u16) (R.symmF u17) (R.symmF a1) (R.symmF u11) u3); let u20 := R.trans 13 17 35 u19 u18; let u21 := R.transF1 (R.symm 13 35 u20) (R.symmF u1); let u22 := R.transF1 (R.symm 13 35 u20) u10; let u23 := R.transF1 (R.symm 13 35 u20) u8; let u24 := of_f (fun u_h => c21761 u_h u22 u21); let u25 := R.symm 26 5 (r4_4 hr21421 (R.symmF u6) (R.symmF u23) (R.symmF a0) (R.symmF u7) (R.symmF u2)); let u26 := R.transF1 (R.symm 9 26 u24) (R.symmF u5); let u27 := R.transF1 (R.symm 9 26 u24) (R.symmF u14); let u28 := R.transF2 (R.symm 5 26 u25) (R.symmF u26); let u29 := R.symm 35 8 (r4_1 hr21429 (R.symmF u0) (R.symmF a0) (R.symmF u4) (R.symmF u28) (R.symmF u13)); let u30 := R.transF2 (R.symm 5 26 u25) (R.symmF u27); let u31 := R.transF2 (R.symm 8 35 u29) (R.symmF u15); c21696 u30 u17 u31
  have c21839 : R.eq 14 35 = false → R.eq 13 27 = false → False := fun a0 a1 => let u0 := hm21447; let u1 := hm21492; let u2 := hm21529; let u3 := hm21546; let u4 := hm21583; let u5 := hm21604; let u6 := hm21626; let u7 := hm21663; let u8 := hm21678; let u9 := hm21679; let u10 := hm21682; let u11 := hm21688; let u12 := of_f (fun u_h => c21838 u_h a1); let u13 := R.transF1 (R.symm 5 35 u12) (R.symmF u1); let u14 := R.transF1 (R.symm 5 35 u12) (R.symmF u2); let u15 := R.transF1 (R.symm 5 35 u12) (R.symmF u9); let u16 := of_f (fun u_h => c21769 u_h u13 u14); let u17 := R.symm 35 18 (r4_1 hr21474 (R.symmF u11) (R.symmF u14) (R.symmF u3) (R.symmF a1) (R.symmF u8)); let u18 := of_f (fun u_h => c21818 u14 u_h a0); let u19 := R.transF1 u17 u13; let u20 := R.transF1 u17 a0; let u21 := R.transF1 u17 u15; let u22 := R.transF1 (R.symm 14 24 u18) u4; let u23 := R.symm 27 12 (r4_2 hr21475 (R.symmF u3) (R.symmF a1) (R.symmF u8) (R.symmF u19) (R.symmF u5)); let u24 := of_f (fun u_h => c21821 u_h u21 u20); let u25 := R.transF1 u16 u22; let u26 := R.transF2 (R.symm 12 27 u23) (R.symmF u0); let u27 := R.symm 19 13 (r4_1 hr21598 (R.symmF u10) (R.symmF u26) u6 u25 (R.symmF u5)); R.transC u24 u27 u7
  have c21840 : R.eq 5 27 = false → R.eq 13 27 = false → False := fun _ a1 => let u0 := hm21442; let u1 := hm21452; let u2 := hm21488; let u3 := hm21492; let u4 := hm21498; let u5 := hm21541; let u6 := hm21566; let u7 := hm21583; let u8 := hm21596; let u9 := hm21640; let u10 := hm21647; let u11 := hm21667; let u12 := hm21688; let u13 := hm21693; let u14 := hm21694; let u15 := of_f (fun u_h => c21838 u_h a1); let u16 := of_f (fun u_h => c21839 u_h a1); let u17 := R.transF1 (R.symm 5 35 u15) u4; let u18 := R.transF1 (R.symm 5 35 u15) (R.symmF u10); let u19 := R.transF1 (R.symm 5 35 u15) (R.symmF u3); let u20 := R.transF1 (R.symm 14 35 u16) (R.symmF u5); let u21 := R.transF1 (R.symm 14 35 u16) u2; let u22 := R.transF1 (R.symm 14 35 u16) u7; let u23 := of_f (fun u_h => c21701 u_h u17 u22); let u24 := of_f (fun u_h => c21697 u_h u19 u20); let u25 := R.transF1 (R.symm 4 25 u23) u8; let u26 := R.transF1 (R.symm 12 27 u24) u9; let u27 := of_f (fun u_h => c21793 u25 u_h u21); let u28 := of_f (fun u_h => c21816 u26 u_h u18); R.transC u27 (R.symm 2 35 u28) u0
  have c21841 : R.eq 13 27 = false → False := fun a0 => let u0 := of_f (fun u_h => c21840 u_h a0); c21837 u0 a0
  exact let u0 := hm21443; let u1 := hm21447; let u2 := hm21452; let u3 := hm21469; let u4 := hm21491; let u5 := hm21497; let u6 := hm21498; let u7 := hm21529; let u8 := hm21545; let u9 := hm21551; let u10 := hm21566; let u11 := hm21578; let u12 := hm21596; let u13 := hm21600; let u14 := hm21604; let u15 := hm21626; let u16 := hm21640; let u17 := hm21659; let u18 := hm21663; let u19 := hm21679; let u20 := hm21682; let u21 := of_t (fun u_h => c21832 u_h); let u22 := of_f (fun u_h => c21841 u_h); let u23 := of_f (fun u_h => c21833 u22 u_h); let u24 := R.transF2 (R.symm 13 27 u22) (R.symmF u1); let u25 := R.transF1 (R.symm 13 27 u22) (R.symmF u3); let u26 := R.transF1 (R.symm 13 27 u22) u15; let u27 := R.transF1 (R.symm 13 27 u22) u14; let u28 := R.transF1 (R.symm 13 27 u22) u7; let u29 := R.transF1 (R.symm 13 34 u23) (R.symmF u4); let u30 := R.transF1 (R.symm 13 34 u23) u7; let u31 := of_f (fun u_h => c21803 u_h u26 u25); let u32 := of_f (fun u_h => c21798 u_h u28 u27); let u33 := R.transF2 u31 u10; let u34 := R.transF1 (R.symm 9 20 u31) (R.symmF u20); let u35 := R.transF2 (R.symm 9 20 u31) (R.symmF u2); let u36 := R.transF2 (R.symm 9 20 u31) (R.symmF u5); let u37 := R.transF2 (R.symm 5 20 u32) u33; let u38 := R.transF2 (R.symm 5 20 u32) (R.symmF u34); let u39 := R.symm 19 12 (r4_2 hr21598 (R.symmF u20) (R.symmF u24) u15 u35 (R.symmF u14)); let u40 := R.symm 19 11 (r4_2 hr21616 (R.symmF u20) (R.symmF u24) u15 u36 (R.symmF u17)); let u41 := R.symm 34 8 (r4_1 hr21439 (R.symmF u13) (R.symmF u30) (R.symmF u18) (R.symmF u38) (R.symmF u19)); let u42 := R.transF1 (R.symm 12 19 u39) u16; let u43 := R.transF1 (R.symm 11 19 u40) u11; let u44 := R.transF2 (R.symm 8 34 u41) u21; let u45 := R.transF2 (R.symm 8 34 u41) (R.symmF u29); let u46 := of_f (fun u_h => c21695 u_h u43 u42); let u47 := R.symm 35 5 (r4_2 hr21429 (R.symmF u0) (R.symmF u44) (R.symmF u8) (R.symmF u37) (R.symmF u19)); let u48 := R.transF2 (R.symm 0 8 u46) u44; let u49 := R.transF2 (R.symm 0 8 u46) u45; let u50 := R.transF1 (R.symm 5 35 u47) u6; c21748 u49 u48 u50

theorem bad24_185 : ¬ PathGood 2 4 (codeToTourney 9 139264) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 139264 c
  have hm21467 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm21496 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm21761 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21526 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm21557 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm21708 : R.eq 13 24 = false := R.symmF (hm2_of hnomono 7 3 5 rfl)
  have hm21546 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm21622 : R.eq 20 34 = false := R.symmF (hm2_of hnomono 8 6 5 rfl)
  have hm21505 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm21635 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm21640 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21566 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm21668 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm21536 : R.eq 24 35 = false := R.symmF (hm2_of hnomono 8 7 3 rfl)
  have hm21575 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm21632 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21458 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm21596 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21652 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm21755 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm21707 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm21626 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm21495 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm21515 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21677 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm21627 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm21432 : R.eq 16 17 = false := R.symmF (hm2_of hnomono 2 6 1 rfl)
  have hm21694 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm21712 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm21437 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm21517 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm21549 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm21568 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm21570 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm21581 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm21582 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm21595 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm21598 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm21659 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm21671 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm21676 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21710 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm21730 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm21443 : R.eq 6 25 = false := R.symmF (hm2_of hnomono 7 4 0 rfl)
  have hm21645 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm21724 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm21735 : R.eq 19 34 = false := R.symmF (hm2_of hnomono 8 6 4 rfl)
  have hm21759 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21460 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21612 : R.eq 16 34 = false := R.symmF (hm2_of hnomono 8 6 1 rfl)
  have hm21613 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm21740 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm21429 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm21478 : R.eq 23 35 = false := R.symmF (hm2_of hnomono 8 7 2 rfl)
  have hm21479 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm21580 : R.eq 17 23 = false := R.symmF (hm2_of hnomono 7 2 6 rfl)
  have hm21672 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm21753 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hr21534 : R.eq 35 27 = false → R.eq 35 16 = false → R.eq 35 0 = false → R.eq 27 16 = false → R.eq 27 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 8 7 6 1 0 rfl
  have hr21544 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 8 = false → R.eq 13 14 = false → R.eq 13 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 3 5 4 2 rfl
  have hr21548 : R.eq 34 20 = false → R.eq 34 14 = false → R.eq 34 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 8 6 5 4 2 rfl
  have hr21571 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr21573 : R.eq 17 18 = false → R.eq 17 13 = false → R.eq 17 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 2 6 3 5 4 rfl
  have hr21585 : R.eq 35 24 = false → R.eq 35 13 = false → R.eq 35 14 = false → R.eq 24 13 = false → R.eq 24 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 8 7 3 5 4 rfl
  have hr21610 : R.eq 35 26 = false → R.eq 35 14 = false → R.eq 35 8 = false → R.eq 26 14 = false → R.eq 26 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 8 7 5 4 2 rfl
  have hr21614 : R.eq 35 25 = false → R.eq 35 9 = false → R.eq 35 13 = false → R.eq 25 9 = false → R.eq 25 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 8 7 4 3 5 rfl
  have hr21641 : R.eq 35 24 = false → R.eq 35 13 = false → R.eq 35 11 = false → R.eq 24 13 = false → R.eq 24 11 = false → R.eq 13 11 = false → False := hr4_of hnorain 8 7 3 5 1 rfl
  have hr21651 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 7 = false → R.eq 13 14 = false → R.eq 13 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 3 5 4 1 rfl
  have hr21661 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 6 = false → R.eq 13 14 = false → R.eq 13 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 7 3 5 4 0 rfl
  have hr21696 : R.eq 18 5 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 3 2 1 0 rfl
  have hr21698 : R.eq 26 14 = false → R.eq 26 8 = false → R.eq 26 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 5 4 2 1 rfl
  have hr21701 : R.eq 8 17 = false → R.eq 8 16 = false → R.eq 8 0 = false → R.eq 17 16 = false → R.eq 17 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 4 2 6 1 0 rfl
  have hr21711 : R.eq 24 5 = false → R.eq 24 2 = false → R.eq 24 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 3 2 1 0 rfl
  have hr21754 : R.eq 8 17 = false → R.eq 8 18 = false → R.eq 8 13 = false → R.eq 17 18 = false → R.eq 17 13 = false → R.eq 18 13 = false → False := hr4_of hnorain 4 2 6 3 5 rfl
  have hr21542 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 14 = false → R.eq 27 20 = false → R.eq 27 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 8 7 6 5 4 rfl
  have hr21483 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have hr21457 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 13 14 = false → R.eq 13 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 6 3 5 4 1 rfl
  have hr21474 : R.eq 35 26 = false → R.eq 35 12 = false → R.eq 35 17 = false → R.eq 26 12 = false → R.eq 26 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 8 7 5 2 6 rfl
  have hr21424 : R.eq 24 5 = false → R.eq 24 17 = false → R.eq 24 19 = false → R.eq 5 17 = false → R.eq 5 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 7 3 2 6 4 rfl
  have hr21464 : R.eq 24 5 = false → R.eq 24 17 = false → R.eq 24 20 = false → R.eq 5 17 = false → R.eq 5 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 7 3 2 6 5 rfl
  have hr21486 : R.eq 14 8 = false → R.eq 14 17 = false → R.eq 14 18 = false → R.eq 8 17 = false → R.eq 8 18 = false → R.eq 17 18 = false → False := hr4_of hnorain 5 4 2 6 3 rfl
  have hr21425 : R.eq 23 17 = false → R.eq 23 20 = false → R.eq 23 14 = false → R.eq 17 20 = false → R.eq 17 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 7 2 6 5 4 rfl
  have hr21520 : R.eq 23 17 = false → R.eq 23 20 = false → R.eq 23 11 = false → R.eq 17 20 = false → R.eq 17 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 7 2 6 5 1 rfl
  have c21792 : R.eq 0 27 = false → R.eq 0 35 = false → R.eq 16 35 = false → False := fun a0 a1 a2 => let u0 := hm21467; let u1 := hm21496; let u2 := hm21761; hr21534 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21797 : R.eq 8 13 = false → R.eq 8 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm21526; let u1 := hm21557; let u2 := hm21708; hr21544 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c21799 : R.eq 8 20 = false → R.eq 8 34 = false → R.eq 14 34 = false → False := fun a0 a1 a2 => let u0 := hm21546; let u1 := hm21557; let u2 := hm21622; hr21548 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21812 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm21505; let u1 := hm21635; let u2 := hm21640; hr21571 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21814 : R.eq 13 17 = false → R.eq 14 17 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm21526; let u1 := hm21566; let u2 := hm21668; hr21573 u1 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u0
  have c21821 : R.eq 13 35 = false → R.eq 14 24 = false → R.eq 14 35 = false → False := fun a0 a1 a2 => let u0 := hm21526; let u1 := hm21536; let u2 := hm21708; hr21585 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c21838 : R.eq 8 26 = false → R.eq 8 35 = false → R.eq 14 35 = false → False := fun a0 a1 a2 => let u0 := hm21557; let u1 := hm21575; let u2 := hm21632; hr21610 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21840 : R.eq 9 35 = false → R.eq 13 25 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21458; let u1 := hm21596; let u2 := hm21652; hr21614 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c21856 : R.eq 11 24 = false → R.eq 11 35 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21536; let u1 := hm21708; let u2 := hm21755; hr21641 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21864 : R.eq 7 13 = false → R.eq 7 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm21526; let u1 := hm21707; let u2 := hm21708; hr21651 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c21870 : R.eq 6 13 = false → R.eq 6 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm21526; let u1 := hm21626; let u2 := hm21708; hr21661 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c21895 : R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm21495; let u1 := hm21515; let u2 := hm21677; hr21696 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21897 : R.eq 2 14 = false → R.eq 2 26 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm21557; let u1 := hm21575; let u2 := hm21627; hr21698 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21900 : R.eq 0 8 = false → R.eq 0 17 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm21432; let u1 := hm21496; let u2 := hm21694; hr21701 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c21907 : R.eq 0 5 = false → R.eq 0 24 = false → R.eq 2 24 = false → False := fun a0 a1 a2 => let u0 := hm21495; let u1 := hm21515; let u2 := hm21712; hr21711 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21939 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm21566; let u1 := hm21668; let u2 := hm21694; hr21754 u2 a1 a0 u0 (R.symmF a2) (R.symmF u1)
  have c21948 : R.eq 14 35 = false → R.eq 34 35 = true → False := fun a0 a1 => let u0 := hm21437; let u1 := hm21517; let u2 := hm21526; let u3 := hm21546; let u4 := hm21549; let u5 := hm21568; let u6 := hm21570; let u7 := hm21575; let u8 := hm21581; let u9 := hm21582; let u10 := hm21595; let u11 := hm21598; let u12 := hm21622; let u13 := hm21627; let u14 := hm21632; let u15 := hm21635; let u16 := hm21640; let u17 := hm21652; let u18 := hm21659; let u19 := hm21668; let u20 := hm21671; let u21 := hm21676; let u22 := hm21707; let u23 := hm21708; let u24 := hm21710; let u25 := hm21730; let u26 := hm21761; let u27 := R.transF1 (R.symm 34 35 a1) u12; let u28 := R.symm 27 14 (r4_4 hr21542 (R.symmF u26) (R.symmF u27) (R.symmF a0) (R.symmF u10) (R.symmF u3)); let u29 := R.transF2 (R.symm 14 27 u28) (R.symmF u4); let u30 := R.transF1 (R.symm 14 27 u28) u2; let u31 := R.transF1 (R.symm 14 27 u28) u15; let u32 := R.symm 19 13 (r4_4 hr21483 (R.symmF u11) (R.symmF u31) (R.symmF u30) (R.symmF u20) u17); let u33 := R.transF2 (R.symm 13 19 u32) (R.symmF u0); let u34 := R.transF1 u32 u25; let u35 := R.transF1 u32 u9; let u36 := of_f (fun u_h => c21814 u33 u_h u29); let u37 := of_f (fun u_h => c21939 u35 u_h u33); let u38 := R.symm 18 7 (r4_2 hr21457 (R.symmF u19) (R.symmF u29) u2 (R.symmF u34) (R.symmF u22)); let u39 := R.transF2 u36 a0; let u40 := R.transF2 u36 u7; let u41 := R.transF1 u36 u18; let u42 := R.transF1 (R.symm 8 18 u37) u13; let u43 := R.transF1 (R.symm 7 18 u38) u21; let u44 := R.symm 35 12 (r4_1 hr21474 (R.symmF u14) (R.symmF u39) (R.symmF u5) (R.symmF u40) u8); let u45 := of_f (fun u_h => c21895 u_h u43 u42); let u46 := R.transF1 (R.symm 12 35 u44) (R.symmF u6); let u47 := R.transF2 (R.symm 0 5 u45) u1; let u48 := R.transF2 (R.symm 0 5 u45) u41; let u49 := of_f (fun u_h => c21821 u46 u_h a0); let u50 := of_f (fun u_h => c21812 u47 u48 u_h); R.transC u50 u49 u24
  have c21949 : R.eq 34 35 = true → False := fun a0 => let u0 := hm21437; let u1 := hm21443; let u2 := hm21526; let u3 := hm21536; let u4 := hm21557; let u5 := hm21598; let u6 := hm21627; let u7 := hm21635; let u8 := hm21645; let u9 := hm21652; let u10 := hm21659; let u11 := hm21676; let u12 := hm21694; let u13 := hm21707; let u14 := hm21708; let u15 := hm21712; let u16 := hm21724; let u17 := hm21735; let u18 := hm21759; let u19 := hm21761; let u20 := of_f (fun u_h => c21948 u_h a0); let u21 := R.transF2 (R.symm 14 35 u20) (R.symmF u3); let u22 := R.transF1 (R.symm 14 35 u20) u2; let u23 := R.transF1 (R.symm 14 35 u20) u7; let u24 := R.transF1 (R.symm 14 35 u20) u4; let u25 := of_f (fun u_h => c21840 u23 u_h u22); let u26 := R.transF1 u25 u1; let u27 := R.transF1 u25 u16; let u28 := R.transF1 u25 u18; let u29 := of_f (fun u_h => c21870 u26 u_h u21); let u30 := of_f (fun u_h => c21797 u27 u_h u21); let u31 := of_f (fun u_h => c21864 u28 u_h u21); let u32 := R.transF1 (R.symm 6 24 u29) (R.symmF u8); let u33 := R.transF1 (R.symm 8 24 u30) u6; let u34 := R.transF1 (R.symm 8 24 u30) (R.symmF u12); let u35 := R.transF1 (R.symm 7 24 u31) u11; let u36 := of_f (fun u_h => c21907 u_h u35 u33); let u37 := r4_4 hr21424 (R.symmF u15) (R.symmF u34) (R.symmF u32) u10 u0; let u38 := R.transF1 u30 u35; let u39 := R.transF2 (R.symm 0 5 u36) u10; let u40 := R.trans 0 5 19 u36 u37; let u41 := of_f (fun u_h => c21900 u38 u39 u_h); let u42 := R.transF2 (R.symm 0 19 u40) u5; let u43 := R.transF2 u41 u24; let u44 := of_f (fun u_h => c21792 u42 u_h u43); let u45 := R.transF2 (R.symm 0 19 u40) u17; R.transC u44 (R.symm 34 35 a0) u45
  have c21950 : R.eq 14 35 = true → False := fun a0 => let u0 := hm21437; let u1 := hm21443; let u2 := hm21460; let u3 := hm21526; let u4 := hm21536; let u5 := hm21557; let u6 := hm21598; let u7 := hm21612; let u8 := hm21613; let u9 := hm21622; let u10 := hm21627; let u11 := hm21635; let u12 := hm21645; let u13 := hm21652; let u14 := hm21659; let u15 := hm21676; let u16 := hm21694; let u17 := hm21707; let u18 := hm21708; let u19 := hm21712; let u20 := hm21724; let u21 := hm21740; let u22 := hm21755; let u23 := hm21759; let u24 := hm21761; let u25 := of_t (fun u_h => c21949 u_h); let u26 := R.transF2 (R.symm 14 35 a0) (R.symmF u25); let u27 := R.transF2 (R.symm 14 35 a0) (R.symmF u4); let u28 := R.transF1 (R.symm 14 35 a0) u3; let u29 := R.transF1 (R.symm 14 35 a0) u11; let u30 := R.transF1 (R.symm 14 35 a0) u5; let u31 := of_f (fun u_h => c21840 u29 u_h u28); let u32 := R.transF1 u31 u1; let u33 := R.transF1 u31 u20; let u34 := R.transF1 u31 u23; let u35 := of_f (fun u_h => c21870 u32 u_h u27); let u36 := of_f (fun u_h => c21797 u33 u_h u27); let u37 := of_f (fun u_h => c21864 u34 u_h u27); let u38 := R.transF1 (R.symm 6 24 u35) (R.symmF u12); let u39 := R.transF1 (R.symm 8 24 u36) u10; let u40 := R.transF1 (R.symm 8 24 u36) (R.symmF u16); let u41 := R.transF1 u36 u19; let u42 := R.transF1 (R.symm 7 24 u37) u15; let u43 := of_f (fun u_h => c21907 u_h u42 u39); let u44 := r4_4 hr21424 (R.symmF u19) (R.symmF u40) (R.symmF u38) u14 u0; let u45 := R.transF1 u36 u42; let u46 := R.transF2 (R.symm 0 5 u43) u14; let u47 := R.trans 0 5 19 u43 u44; let u48 := of_f (fun u_h => c21900 u45 u46 u_h); let u49 := R.transF2 (R.symm 0 19 u47) u6; let u50 := R.transF2 u48 u30; let u51 := R.transF2 (R.symm 8 16 u48) u7; let u52 := of_f (fun u_h => c21792 u49 u_h u50); let u53 := of_f (fun u_h => c21799 u_h u51 u26); let u54 := R.transF1 (R.symm 8 20 u53) u41; let u55 := R.symm 24 20 (r4_2 hr21464 (R.symmF u19) (R.symmF u40) u14 u54 u21); let u56 := R.transF1 (R.symm 0 35 u52) (R.symmF u2); let u57 := R.transF1 (R.symm 20 24 u55) u8; c21856 u57 u56 u28
  have c21951 : R.eq 14 27 = true → False := fun a0 => let u0 := hm21437; let u1 := hm21517; let u2 := hm21526; let u3 := hm21549; let u4 := hm21568; let u5 := hm21570; let u6 := hm21575; let u7 := hm21581; let u8 := hm21582; let u9 := hm21598; let u10 := hm21627; let u11 := hm21632; let u12 := hm21635; let u13 := hm21640; let u14 := hm21652; let u15 := hm21659; let u16 := hm21668; let u17 := hm21671; let u18 := hm21676; let u19 := hm21707; let u20 := hm21708; let u21 := hm21710; let u22 := hm21730; let u23 := of_t (fun u_h => c21950 u_h); let u24 := R.transF2 (R.symm 14 27 a0) (R.symmF u3); let u25 := R.transF1 (R.symm 14 27 a0) u2; let u26 := R.transF1 (R.symm 14 27 a0) u12; let u27 := R.symm 19 13 (r4_4 hr21483 (R.symmF u9) (R.symmF u26) (R.symmF u25) (R.symmF u17) u14); let u28 := R.transF2 (R.symm 13 19 u27) (R.symmF u0); let u29 := of_f (fun u_h => c21814 u28 u_h u24); let u30 := R.transF2 u29 u6; let u31 := R.transF1 u27 u22; let u32 := R.transF1 u27 u8; let u33 := R.transF2 u29 u23; let u34 := R.symm 35 12 (r4_1 hr21474 (R.symmF u11) (R.symmF u33) (R.symmF u4) (R.symmF u30) u7); let u35 := R.transF1 u29 u15; let u36 := R.symm 18 7 (r4_2 hr21457 (R.symmF u16) (R.symmF u24) u2 (R.symmF u31) (R.symmF u19)); let u37 := of_f (fun u_h => c21939 u32 u_h u28); let u38 := R.transF1 (R.symm 12 35 u34) (R.symmF u5); let u39 := R.transF1 (R.symm 7 18 u36) u18; let u40 := R.transF1 (R.symm 8 18 u37) u10; let u41 := of_f (fun u_h => c21895 u_h u39 u40); let u42 := R.transF2 (R.symm 0 5 u41) u1; let u43 := of_f (fun u_h => c21821 u38 u_h u23); let u44 := R.transF2 (R.symm 0 5 u41) u35; let u45 := of_f (fun u_h => c21812 u42 u44 u_h); R.transC u45 u43 u21
  have c22147 : R.eq 14 18 = false → False := fun a0 => let u0 := hm21429; let u1 := hm21536; let u2 := hm21546; let u3 := hm21557; let u4 := hm21566; let u5 := hm21568; let u6 := hm21575; let u7 := hm21581; let u8 := hm21595; let u9 := hm21632; let u10 := hm21659; let u11 := hm21668; let u12 := hm21677; let u13 := hm21694; let u14 := hm21708; let u15 := hm21712; let u16 := hm21740; let u17 := hm21761; let u18 := of_t (fun u_h => c21950 u_h); let u19 := of_t (fun u_h => c21951 u_h); let u20 := R.symm 35 20 (r4_1 hr21542 (R.symmF u17) (R.symmF u18) (R.symmF u8) (R.symmF u19) (R.symmF u2)); let u21 := R.transF2 (R.symm 20 35 u20) (R.symmF u1); let u22 := R.transF1 (R.symm 20 35 u20) u16; let u23 := R.transF1 (R.symm 20 35 u20) u0; let u24 := R.symm 26 17 (r4_4 hr21474 (R.symmF u9) (R.symmF u23) (R.symmF u22) (R.symmF u5) u7); let u25 := R.transF1 u24 u6; let u26 := R.transF1 (R.symm 17 26 u24) u13; let u27 := of_f (fun u_h => c21838 u26 u_h u18); let u28 := R.trans 8 35 20 u27 (R.symm 20 35 u20); let u29 := r4_4 hr21486 (R.symmF u3) u25 a0 u13 u4; let u30 := of_f (fun u_h => c21814 u_h u25 a0); let u31 := R.transF1 u29 u12; let u32 := R.transF2 u30 u14; let u33 := R.transF1 (R.symm 8 20 u28) u31; hr21464 (R.symmF u15) (R.symmF u32) (R.symmF u21) u10 u33 u16
  exact let u0 := hm21429; let u1 := hm21460; let u2 := hm21478; let u3 := hm21479; let u4 := hm21517; let u5 := hm21546; let u6 := hm21566; let u7 := hm21568; let u8 := hm21575; let u9 := hm21580; let u10 := hm21581; let u11 := hm21595; let u12 := hm21613; let u13 := hm21632; let u14 := hm21635; let u15 := hm21640; let u16 := hm21672; let u17 := hm21694; let u18 := hm21740; let u19 := hm21753; let u20 := hm21761; let u21 := of_t (fun u_h => c21950 u_h); let u22 := of_t (fun u_h => c21951 u_h); let u23 := R.symm 35 20 (r4_1 hr21542 (R.symmF u20) (R.symmF u21) (R.symmF u11) (R.symmF u22) (R.symmF u5)); let u24 := R.transF2 (R.symm 20 35 u23) (R.symmF u2); let u25 := R.transF1 (R.symm 20 35 u23) u18; let u26 := R.transF1 (R.symm 20 35 u23) u0; let u27 := R.symm 26 17 (r4_4 hr21474 (R.symmF u13) (R.symmF u26) (R.symmF u25) (R.symmF u7) u10); let u28 := R.transF1 u27 u8; let u29 := R.transF1 (R.symm 17 26 u27) (R.symmF u6); let u30 := R.transF1 (R.symm 17 26 u27) u17; let u31 := R.transF1 u27 u19; let u32 := R.symm 23 14 (r4_2 hr21425 (R.symmF u9) (R.symmF u24) u18 (R.symmF u28) (R.symmF u5)); let u33 := R.symm 23 11 (r4_2 hr21520 (R.symmF u9) (R.symmF u24) u18 (R.symmF u31) (R.symmF u12)); let u34 := R.transF1 u32 u3; let u35 := R.transF1 (R.symm 11 23 u33) u1; let u36 := of_f (fun u_h => c21897 u34 u_h u30); let u37 := R.transF1 u32 u35; let u38 := R.transF2 (R.symm 2 26 u36) (R.symmF u29); let u39 := of_f (fun u_h => c22147 u_h); let u40 := R.transF1 (R.symm 14 18 u39) u37; let u41 := R.transF1 u39 u16; let u42 := of_f (fun u_h => c21895 u_h u40 u38); let u43 := of_f (fun u_h => c21812 u_h u37 u41); R.transC (R.symm 0 5 u42) u43 u4

theorem bad24_186 : ¬ PathGood 2 4 (codeToTourney 9 262176) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 262176 c
  have hm21443 : R.eq 16 18 = false := R.symmF (hm2_of hnomono 3 6 1 rfl)
  have hm21486 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm21650 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm21427 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm21632 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm21675 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm21492 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm21649 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21697 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm21625 : R.eq 18 24 = false := R.symmF (hm2_of hnomono 7 3 6 rfl)
  have hm21500 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21539 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm21611 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm21529 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm21676 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm21495 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm21621 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm21623 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21573 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm21725 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21544 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm21645 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm21690 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm21515 : R.eq 24 35 = false := R.symmF (hm2_of hnomono 8 7 3 rfl)
  have hm21450 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm21565 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm21536 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm21560 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm21493 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm21520 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm21446 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm21457 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm21575 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21471 : R.eq 23 35 = false := R.symmF (hm2_of hnomono 8 7 2 rfl)
  have hm21672 : R.eq 5 23 = false := R.symmF (hm2_of hnomono 7 2 3 rfl)
  have hm21592 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm21685 : R.eq 14 33 = false := R.symmF (hm2_of hnomono 8 5 4 rfl)
  have hm21468 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm21513 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm21576 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm21634 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm21665 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm21678 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm21718 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21518 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm21545 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm21568 : R.eq 12 33 = false := R.symmF (hm2_of hnomono 8 5 2 rfl)
  have hm21616 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21644 : R.eq 13 33 = false := R.symmF (hm2_of hnomono 8 5 3 rfl)
  have hm21472 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm21552 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm21692 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm21707 : R.eq 1 23 = false := R.symmF (hm2_of hnomono 7 2 0 rfl)
  have hm21460 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21488 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm21680 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm21715 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hr21445 : R.eq 5 18 = false → R.eq 5 16 = false → R.eq 5 0 = false → R.eq 18 16 = false → R.eq 18 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 2 3 6 1 0 rfl
  have hr21452 : R.eq 18 20 = false → R.eq 18 12 = false → R.eq 18 2 = false → R.eq 20 12 = false → R.eq 20 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 3 6 5 2 1 rfl
  have hr21506 : R.eq 18 19 = false → R.eq 18 7 = false → R.eq 18 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 3 6 4 1 0 rfl
  have hr21519 : R.eq 24 18 = false → R.eq 24 20 = false → R.eq 24 12 = false → R.eq 18 20 = false → R.eq 18 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 7 3 6 5 2 rfl
  have hr21535 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 4 2 1 0 rfl
  have hr21538 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 6 5 4 1 rfl
  have hr21548 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr21577 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 12 = false → R.eq 27 20 = false → R.eq 27 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 8 7 6 5 2 rfl
  have hr21580 : R.eq 13 18 = false → R.eq 13 17 = false → R.eq 13 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 5 3 6 2 0 rfl
  have hr21594 : R.eq 35 24 = false → R.eq 35 18 = false → R.eq 35 20 = false → R.eq 24 18 = false → R.eq 24 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 8 7 3 6 5 rfl
  have hr21643 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 2 = false → R.eq 27 17 = false → R.eq 27 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 8 7 6 2 1 rfl
  have hr21651 : R.eq 24 18 = false → R.eq 24 17 = false → R.eq 24 2 = false → R.eq 18 17 = false → R.eq 18 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 7 3 6 2 1 rfl
  have hr21653 : R.eq 18 19 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 3 6 4 2 0 rfl
  have hr21655 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr21667 : R.eq 35 25 = false → R.eq 35 9 = false → R.eq 35 18 = false → R.eq 25 9 = false → R.eq 25 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 8 7 4 3 6 rfl
  have hr21679 : R.eq 35 23 = false → R.eq 35 5 = false → R.eq 35 18 = false → R.eq 23 5 = false → R.eq 23 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 8 7 2 3 6 rfl
  have hr21699 : R.eq 24 18 = false → R.eq 24 20 = false → R.eq 24 11 = false → R.eq 18 20 = false → R.eq 18 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 7 3 6 5 1 rfl
  have hr21705 : R.eq 33 14 = false → R.eq 33 9 = false → R.eq 33 18 = false → R.eq 14 9 = false → R.eq 14 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 8 5 4 3 6 rfl
  have hr21709 : R.eq 24 18 = false → R.eq 24 20 = false → R.eq 24 14 = false → R.eq 18 20 = false → R.eq 18 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 7 3 6 5 4 rfl
  have hr21714 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 1 = false → R.eq 27 17 = false → R.eq 27 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 8 7 6 2 0 rfl
  have hr21502 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 5 = false → R.eq 27 17 = false → R.eq 27 5 = false → R.eq 17 5 = false → False := hr4_of hnorain 8 7 6 2 3 rfl
  have hr21505 : R.eq 35 26 = false → R.eq 35 13 = false → R.eq 35 18 = false → R.eq 26 13 = false → R.eq 26 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 8 7 5 3 6 rfl
  have hr21473 : R.eq 24 18 = false → R.eq 24 17 = false → R.eq 24 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 7 3 6 2 0 rfl
  have hr21436 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr21421 : R.eq 35 26 = false → R.eq 35 12 = false → R.eq 35 5 = false → R.eq 26 12 = false → R.eq 26 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 8 7 5 2 3 rfl
  have hr21430 : R.eq 14 8 = false → R.eq 14 5 = false → R.eq 14 4 = false → R.eq 8 5 = false → R.eq 8 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 5 4 2 3 1 rfl
  have c21729 : R.eq 0 5 = false → R.eq 0 18 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm21443; let u1 := hm21486; let u2 := hm21650; hr21445 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c21733 : R.eq 2 18 = false → R.eq 2 20 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm21427; let u1 := hm21632; let u2 := hm21675; hr21452 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c21742 : R.eq 0 18 = false → R.eq 0 19 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm21492; let u1 := hm21649; let u2 := hm21697; hr21506 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c21750 : R.eq 12 18 = false → R.eq 12 24 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm21427; let u1 := hm21625; let u2 := hm21675; hr21519 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u0)
  have c21758 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm21500; let u1 := hm21539; let u2 := hm21611; hr21535 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21759 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm21529; let u1 := hm21675; let u2 := hm21676; hr21538 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c21764 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm21495; let u1 := hm21621; let u2 := hm21623; hr21548 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21781 : R.eq 12 27 = false → R.eq 12 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21427; let u1 := hm21573; let u2 := hm21725; hr21577 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21784 : R.eq 1 13 = false → R.eq 1 18 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm21544; let u1 := hm21645; let u2 := hm21690; hr21580 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c21794 : R.eq 18 35 = false → R.eq 20 24 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21515; let u1 := hm21625; let u2 := hm21675; hr21594 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c21827 : R.eq 2 27 = false → R.eq 2 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21450; let u1 := hm21565; let u2 := hm21725; hr21643 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21830 : R.eq 2 18 = false → R.eq 2 24 = false → R.eq 17 24 = false → False := fun a0 a1 a2 => let u0 := hm21450; let u1 := hm21544; let u2 := hm21625; hr21651 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21832 : R.eq 1 18 = false → R.eq 1 19 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm21492; let u1 := hm21536; let u2 := hm21560; hr21653 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c21834 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm21493; let u1 := hm21520; let u2 := hm21623; hr21655 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21844 : R.eq 9 35 = false → R.eq 18 25 = false → R.eq 18 35 = false → False := fun a0 a1 a2 => let u0 := hm21446; let u1 := hm21457; let u2 := hm21575; hr21667 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c21852 : R.eq 5 35 = false → R.eq 18 23 = false → R.eq 18 35 = false → False := fun a0 a1 a2 => let u0 := hm21471; let u1 := hm21650; let u2 := hm21672; hr21679 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c21866 : R.eq 11 18 = false → R.eq 11 24 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm21592; let u1 := hm21625; let u2 := hm21675; hr21699 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u0)
  have c21870 : R.eq 9 33 = false → R.eq 14 18 = false → R.eq 18 33 = false → False := fun a0 a1 a2 => let u0 := hm21446; let u1 := hm21621; let u2 := hm21685; hr21705 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u0
  have c21872 : R.eq 14 18 = false → R.eq 14 24 = false → R.eq 20 24 = false → False := fun a0 a1 a2 => let u0 := hm21529; let u1 := hm21625; let u2 := hm21675; hr21709 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u0)
  have c21875 : R.eq 1 27 = false → R.eq 1 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21565; let u1 := hm21690; let u2 := hm21725; hr21714 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21890 : R.eq 12 35 = true → R.eq 17 35 = false → False := fun a0 a1 => let u0 := hm21446; let u1 := hm21468; let u2 := hm21486; let u3 := hm21500; let u4 := hm21513; let u5 := hm21539; let u6 := hm21565; let u7 := hm21573; let u8 := hm21576; let u9 := hm21621; let u10 := hm21623; let u11 := hm21632; let u12 := hm21634; let u13 := hm21645; let u14 := hm21650; let u15 := hm21665; let u16 := hm21675; let u17 := hm21678; let u18 := hm21725; let u19 := R.transF1 (R.symm 12 35 a0) u15; let u20 := of_f (fun u_h => c21875 u_h u19 a1); let u21 := R.transF1 (R.symm 12 35 a0) u11; let u22 := of_f (fun u_h => c21827 u_h u21 a1); let u23 := R.transF1 (R.symm 12 35 a0) u4; let u24 := R.symm 27 5 (r4_4 hr21502 (R.symmF u18) (R.symmF a1) (R.symmF u23) (R.symmF u6) (R.symmF u12)); let u25 := R.transF2 (R.symm 1 27 u20) (R.symmF u8); let u26 := R.transF1 (R.symm 2 27 u22) u3; let u27 := R.trans 1 27 2 u20 (R.symm 2 27 u22); let u28 := R.transF2 (R.symm 2 27 u22) (R.symmF u7); let u29 := R.transF1 u24 u26; let u30 := R.trans 1 27 5 u20 (R.symm 5 27 u24); let u31 := R.transF2 (R.symm 1 5 u30) u14; let u32 := R.transF2 u27 u31; let u33 := of_f (fun u_h => c21733 u32 u28 u_h); let u34 := R.transF2 (R.symm 5 27 u24) (R.symmF u1); let u35 := of_f (fun u_h => c21832 u31 u25 u_h); let u36 := R.trans 18 12 35 (R.symm 12 18 u33) a0; let u37 := of_f (fun u_h => c21729 u29 u_h u34); let u38 := R.transF2 (R.symm 0 18 u37) (R.symmF u13); let u39 := R.transF2 (R.symm 0 18 u37) u16; let u40 := of_f (fun u_h => c21834 u38 u39 u_h); let u41 := R.transF2 u40 u17; let u42 := R.transF1 (R.symm 8 18 u35) (R.symmF u5); let u43 := of_f (fun u_h => c21872 u42 u_h u41); let u44 := R.transF1 u43 u17; let u45 := R.transF1 (R.symm 18 35 u36) u42; let u46 := R.trans 0 18 35 u37 u36; let u47 := R.transF2 (R.symm 0 35 u46) (R.symmF u45); let u48 := R.transF2 (R.symm 0 18 u37) (R.symmF u0); c21764 u48 u47 u44
  have c21891 : R.eq 14 18 = false → R.eq 7 20 = false → R.eq 18 33 = false → R.eq 18 35 = false → R.eq 33 35 = false → False := fun a0 a1 a2 a3 a4 => let u0 := hm21675; let u1 := hm21676; let u2 := hm21718; let u3 := of_f (fun u_h => c21759 u_h a1 a0); let u4 := of_f (fun u_h => c21870 u_h a0 a2); let u5 := R.transF2 u3 u2; let u6 := of_f (fun u_h => c21844 u_h u5 a3); R.transC (R.symm 9 33 u4) u6 a4
  have c21892 : R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21500; let u1 := hm21513; let u2 := hm21518; let u3 := hm21529; let u4 := hm21539; let u5 := hm21545; let u6 := hm21560; let u7 := hm21565; let u8 := hm21568; let u9 := hm21611; let u10 := hm21616; let u11 := hm21625; let u12 := hm21632; let u13 := hm21634; let u14 := hm21644; let u15 := hm21645; let u16 := hm21649; let u17 := hm21650; let u18 := hm21665; let u19 := hm21675; let u20 := hm21676; let u21 := hm21678; let u22 := hm21697; let u23 := hm21725; let u24 := of_t (fun u_h => c21890 u_h a0); let u25 := of_f (fun u_h => c21781 u_h u24 a1); let u26 := R.transF1 (R.symm 12 27 u25) u18; let u27 := R.transF1 (R.symm 12 27 u25) u12; let u28 := R.transF1 (R.symm 12 27 u25) u1; let u29 := of_f (fun u_h => c21875 u26 u_h a0); let u30 := of_f (fun u_h => c21827 u27 u_h a0); let u31 := R.symm 35 5 (r4_2 hr21502 (R.symmF u23) (R.symmF a0) (R.symmF u7) (R.symmF u28) (R.symmF u13)); let u32 := R.trans 1 35 5 u29 (R.symm 5 35 u31); let u33 := R.transF1 (R.symm 2 35 u30) u0; let u34 := R.trans 1 35 2 u29 (R.symm 2 35 u30); let u35 := R.transF2 (R.symm 2 35 u30) (R.symmF a1); let u36 := R.transF1 (R.symm 5 35 u31) (R.symmF u17); let u37 := of_f (fun u_h => c21794 u36 u_h a1); let u38 := R.transF1 u37 u21; let u39 := R.transF2 (R.symm 1 5 u32) u17; let u40 := R.transF2 u34 u39; let u41 := of_f (fun u_h => c21733 u40 u35 u_h); let u42 := R.transF2 u41 u5; let u43 := R.symm 35 13 (r4_1 hr21505 (R.symmF u10) (R.symmF u36) (R.symmF u2) (R.symmF u42) u15); let u44 := R.transF1 u43 u33; let u45 := of_f (fun u_h => c21834 u44 u_h u38); let u46 := R.transF2 u41 u8; let u47 := R.transF1 (R.symm 13 35 u43) (R.symmF u14); let u48 := R.transF2 (R.symm 0 20 u45) (R.symmF u3); let u49 := R.transF1 (R.symm 0 20 u45) (R.symmF u16); let u50 := R.transF2 (R.symm 0 20 u45) (R.symmF u19); let u51 := of_f (fun u_h => c21891 u_h u49 u46 u36 u47); let u52 := R.transF1 (R.symm 14 18 u51) u20; let u53 := of_f (fun u_h => c21742 u50 u_h u52); let u54 := R.transF2 (R.symm 0 19 u53) (R.symmF u6); let u55 := of_f (fun u_h => c21758 u54 u48 u_h); R.transC u55 u51 u40
  have c21893 : R.eq 14 18 = true → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21472; let u1 := hm21500; let u2 := hm21515; let u3 := hm21518; let u4 := hm21529; let u5 := hm21539; let u6 := hm21544; let u7 := hm21552; let u8 := hm21560; let u9 := hm21611; let u10 := hm21616; let u11 := hm21625; let u12 := hm21634; let u13 := hm21645; let u14 := hm21649; let u15 := hm21675; let u16 := hm21676; let u17 := hm21678; let u18 := hm21697; let u19 := R.transF2 a0 u7; let u20 := of_f (fun u_h => c21892 u_h a1); let u21 := R.transF2 (R.symm 17 35 u20) (R.symmF u2); let u22 := R.transF1 (R.symm 17 35 u20) (R.symmF u6); let u23 := R.transF1 (R.symm 17 35 u20) u12; let u24 := of_f (fun u_h => c21794 u22 u_h a1); let u25 := R.symm 35 13 (r4_1 hr21505 (R.symmF u10) (R.symmF u22) (R.symmF u3) (R.symmF u19) u13); let u26 := of_f (fun u_h => c21852 u23 u_h u22); let u27 := R.transF1 (R.symm 20 24 u24) u4; let u28 := R.transF1 u24 u17; let u29 := R.transF1 u26 u0; let u30 := of_f (fun u_h => c21830 u29 u_h u21); let u31 := R.transF1 (R.symm 2 24 u30) u1; let u32 := R.transF2 (R.symm 2 24 u30) (R.symmF u27); let u33 := R.transF1 u24 u31; let u34 := of_f (fun u_h => c21834 u_h u33 u28); let u35 := R.trans 0 13 35 u34 u25; let u36 := R.transF2 (R.symm 14 18 a0) u22; let u37 := R.transF1 (R.symm 14 18 a0) u16; let u38 := R.transF2 (R.symm 0 13 u34) u13; let u39 := R.transF2 (R.symm 0 35 u35) (R.symmF u36); let u40 := of_f (fun u_h => c21758 u_h u39 u32); let u41 := of_f (fun u_h => c21742 u38 u_h u37); R.transC (R.symm 0 8 u40) u41 u8
  have c21894 : R.eq 20 35 = false → False := fun a0 => let u0 := hm21472; let u1 := hm21493; let u2 := hm21500; let u3 := hm21515; let u4 := hm21529; let u5 := hm21536; let u6 := hm21539; let u7 := hm21544; let u8 := hm21611; let u9 := hm21621; let u10 := hm21625; let u11 := hm21634; let u12 := hm21645; let u13 := hm21675; let u14 := hm21678; let u15 := hm21690; let u16 := hm21692; let u17 := hm21707; let u18 := of_f (fun u_h => c21892 u_h a0); let u19 := of_t (fun u_h => c21893 u_h a0); let u20 := R.transF2 (R.symm 17 35 u18) (R.symmF u3); let u21 := R.transF1 (R.symm 17 35 u18) (R.symmF u7); let u22 := R.transF1 (R.symm 17 35 u18) u11; let u23 := of_f (fun u_h => c21794 u21 u_h a0); let u24 := of_f (fun u_h => c21852 u22 u_h u21); let u25 := R.transF1 (R.symm 20 24 u23) u4; let u26 := R.transF1 (R.symm 20 24 u23) u1; let u27 := R.transF1 u23 u14; let u28 := R.transF1 u24 u17; let u29 := R.transF1 u24 u0; let u30 := R.symm 24 1 (r4_2 hr21473 (R.symmF u10) (R.symmF u20) (R.symmF u7) (R.symmF u28) (R.symmF u15)); let u31 := of_f (fun u_h => c21830 u29 u_h u20); let u32 := R.trans 1 24 20 u30 (R.symm 20 24 u23); let u33 := R.transF2 (R.symm 1 24 u30) (R.symmF u26); let u34 := R.transF1 (R.symm 2 24 u31) u2; let u35 := R.transF2 (R.symm 2 24 u31) (R.symmF u25); let u36 := R.transF1 (R.symm 1 20 u32) (R.symmF u5); let u37 := of_f (fun u_h => c21784 u33 u28 u_h); let u38 := R.transF1 u23 u34; let u39 := R.symm 18 8 (r4_2 hr21436 u13 (R.symmF u19) (R.symmF u4) (R.symmF u36) (R.symmF u6)); let u40 := R.trans 13 17 35 u37 u18; let u41 := of_f (fun u_h => c21834 u_h u38 u27); let u42 := R.transF2 u39 u16; let u43 := R.transF2 (R.symm 8 18 u39) (R.symmF u12); let u44 := R.trans 0 13 35 u41 u40; let u45 := R.transF2 (R.symm 0 13 u41) (R.symmF u43); let u46 := of_f (fun u_h => c21758 u45 u_h u35); let u47 := of_f (fun u_h => c21844 u_h u42 u21); let u48 := R.trans 0 35 9 u44 (R.symm 9 35 u47); R.transC (R.symm 0 9 u48) u46 u9
  exact let u0 := hm21427; let u1 := hm21460; let u2 := hm21488; let u3 := hm21493; let u4 := hm21513; let u5 := hm21515; let u6 := hm21518; let u7 := hm21529; let u8 := hm21539; let u9 := hm21545; let u10 := hm21552; let u11 := hm21611; let u12 := hm21616; let u13 := hm21623; let u14 := hm21625; let u15 := hm21632; let u16 := hm21645; let u17 := hm21650; let u18 := hm21675; let u19 := hm21678; let u20 := hm21680; let u21 := hm21715; let u22 := of_f (fun u_h => c21894 u_h); let u23 := R.transF1 (R.symm 20 35 u22) u7; let u24 := R.transF2 (R.symm 20 35 u22) (R.symmF u5); let u25 := R.transF1 (R.symm 20 35 u22) u18; let u26 := R.transF1 (R.symm 20 35 u22) u3; let u27 := R.transF1 (R.symm 20 35 u22) u0; let u28 := R.symm 26 18 (r4_4 hr21505 (R.symmF u12) (R.symmF u26) (R.symmF u25) (R.symmF u6) u16); let u29 := R.transF1 u28 u10; let u30 := R.transF1 u28 u21; let u31 := R.transF1 u28 u9; let u32 := R.transF1 (R.symm 18 26 u28) u17; let u33 := of_f (fun u_h => c21872 u29 u_h u24); let u34 := of_f (fun u_h => c21866 u30 u_h u24); let u35 := of_f (fun u_h => c21750 u31 u_h u24); let u36 := R.symm 35 5 (r4_2 hr21421 (R.symmF u12) (R.symmF u27) (R.symmF u9) (R.symmF u32) (R.symmF u4)); let u37 := R.transF1 u33 u19; let u38 := R.transF1 (R.symm 11 24 u34) u1; let u39 := R.transF1 (R.symm 12 24 u35) u15; let u40 := R.transF2 (R.symm 5 35 u36) (R.symmF u23); let u41 := R.symm 8 4 (r4_4 hr21430 (R.symmF u8) (R.symmF u40) (R.symmF u37) (R.symmF u2) (R.symmF u20)); let u42 := R.transF1 u33 u38; let u43 := R.transF1 u33 u39; let u44 := R.transF1 (R.symm 4 8 u41) u13; c21758 u44 u42 u43

theorem bad24_187 : ¬ PathGood 2 4 (codeToTourney 9 524288) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 524288 c
  have hm21439 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm21451 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm21654 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21532 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm21661 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm21424 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm21564 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm21591 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21625 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm21644 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm21540 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm21562 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm21567 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm21549 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm21443 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21446 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm21637 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm21649 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm21658 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm21547 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm21579 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm21538 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm21660 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm21531 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm21489 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm21659 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21437 : R.eq 18 34 = false := R.symmF (hm2_of hnomono 8 6 3 rfl)
  have hm21442 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21490 : R.eq 16 34 = false := R.symmF (hm2_of hnomono 8 6 1 rfl)
  have hm21508 : R.eq 17 34 = false := R.symmF (hm2_of hnomono 8 6 2 rfl)
  have hm21515 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm21529 : R.eq 20 34 = false := R.symmF (hm2_of hnomono 8 6 5 rfl)
  have hm21588 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm21620 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm21640 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm21662 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm21453 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm21481 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm21545 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm21635 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21472 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm21648 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm21494 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm21498 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm21509 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm21568 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21575 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21595 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm21612 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm21630 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hr21447 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 12 = false → R.eq 27 20 = false → R.eq 27 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 8 7 6 5 2 rfl
  have hr21480 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have hr21485 : R.eq 25 9 = false → R.eq 25 4 = false → R.eq 25 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 4 3 1 0 rfl
  have hr21542 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 12 = false → R.eq 19 20 = false → R.eq 19 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 7 4 6 5 2 rfl
  have hr21550 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr21563 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr21594 : R.eq 35 25 = false → R.eq 35 19 = false → R.eq 35 20 = false → R.eq 25 19 = false → R.eq 25 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 8 7 4 6 5 rfl
  have hr21604 : R.eq 25 9 = false → R.eq 25 5 = false → R.eq 25 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 4 3 2 1 rfl
  have hr21606 : R.eq 19 18 = false → R.eq 19 4 = false → R.eq 19 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 6 3 1 0 rfl
  have hr21614 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have hr21627 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr21631 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 1 = false → R.eq 27 17 = false → R.eq 27 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 8 7 6 2 0 rfl
  have hr21639 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 2 = false → R.eq 27 17 = false → R.eq 27 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 8 7 6 2 1 rfl
  have hr21645 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 5 4 1 0 rfl
  have hr21496 : R.eq 35 27 = false → R.eq 35 16 = false → R.eq 35 0 = false → R.eq 27 16 = false → R.eq 27 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 8 7 6 1 0 rfl
  have hr21527 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr21448 : R.eq 35 27 = false → R.eq 35 18 = false → R.eq 35 4 = false → R.eq 27 18 = false → R.eq 27 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 8 7 6 3 1 rfl
  have hr21495 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 13 = false → R.eq 19 20 = false → R.eq 19 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 7 4 6 5 3 rfl
  have hr21482 : R.eq 35 27 = false → R.eq 35 18 = false → R.eq 35 5 = false → R.eq 27 18 = false → R.eq 27 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 8 7 6 3 2 rfl
  have hr21444 : R.eq 34 20 = false → R.eq 34 12 = false → R.eq 34 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 8 6 5 2 0 rfl
  have hr21466 : R.eq 14 19 = false → R.eq 14 16 = false → R.eq 14 0 = false → R.eq 19 16 = false → R.eq 19 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 5 4 6 1 0 rfl
  have hr21425 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr21471 : R.eq 35 26 = false → R.eq 35 14 = false → R.eq 35 19 = false → R.eq 26 14 = false → R.eq 26 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 8 7 5 4 6 rfl
  have hr21463 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 11 = false → R.eq 19 20 = false → R.eq 19 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 7 4 6 5 1 rfl
  have c21665 : R.eq 12 27 = false → R.eq 12 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21439; let u1 := hm21451; let u2 := hm21654; hr21447 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21680 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm21439; let u1 := hm21532; let u2 := hm21661; hr21480 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21681 : R.eq 0 9 = false → R.eq 0 25 = false → R.eq 4 25 = false → False := fun a0 a1 a2 => let u0 := hm21424; let u1 := hm21564; let u2 := hm21591; hr21485 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21702 : R.eq 12 19 = false → R.eq 12 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm21451; let u1 := hm21625; let u2 := hm21644; hr21542 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c21706 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm21540; let u1 := hm21562; let u2 := hm21567; hr21550 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21712 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm21540; let u1 := hm21549; let u2 := hm21567; hr21563 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21731 : R.eq 19 35 = false → R.eq 20 25 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21443; let u1 := hm21625; let u2 := hm21644; hr21594 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c21737 : R.eq 2 9 = false → R.eq 2 25 = false → R.eq 5 25 = false → False := fun a0 a1 a2 => let u0 := hm21446; let u1 := hm21564; let u2 := hm21637; hr21604 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21739 : R.eq 0 18 = false → R.eq 0 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm21591; let u1 := hm21649; let u2 := hm21658; hr21606 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21745 : R.eq 0 18 = false → R.eq 0 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm21547; let u1 := hm21591; let u2 := hm21649; hr21614 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21750 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm21439; let u1 := hm21540; let u2 := hm21579; hr21627 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21752 : R.eq 1 27 = false → R.eq 1 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21538; let u1 := hm21654; let u2 := hm21660; hr21631 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21758 : R.eq 2 27 = false → R.eq 2 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21531; let u1 := hm21654; let u2 := hm21660; hr21639 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21760 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm21489; let u1 := hm21540; let u2 := hm21659; hr21645 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21770 : R.eq 12 27 = true → R.eq 34 35 = true → False := fun a0 a1 => let u0 := hm21424; let u1 := hm21437; let u2 := hm21439; let u3 := hm21442; let u4 := hm21443; let u5 := hm21446; let u6 := hm21490; let u7 := hm21508; let u8 := hm21515; let u9 := hm21529; let u10 := hm21532; let u11 := hm21547; let u12 := hm21564; let u13 := hm21588; let u14 := hm21591; let u15 := hm21620; let u16 := hm21625; let u17 := hm21637; let u18 := hm21640; let u19 := hm21644; let u20 := hm21649; let u21 := hm21654; let u22 := hm21658; let u23 := hm21660; let u24 := hm21661; let u25 := hm21662; let u26 := R.transF1 (R.symm 12 27 a0) u15; let u27 := R.transF1 (R.symm 34 35 a1) u9; let u28 := R.transF1 (R.symm 34 35 a1) u1; let u29 := R.transF1 (R.symm 34 35 a1) u6; let u30 := R.transF1 (R.symm 34 35 a1) u7; let u31 := of_f (fun u_h => c21758 u26 u_h u30); let u32 := R.transF1 (R.symm 2 35 u31) u3; let u33 := R.transF2 (R.symm 2 35 u31) (R.symmF u4); let u34 := R.symm 27 0 (r4_4 hr21496 (R.symmF u21) (R.symmF u29) (R.symmF u32) (R.symmF u13) (R.symmF u18)); let u35 := R.transF2 (R.symm 0 27 u34) (R.symmF u2); let u36 := R.transF2 (R.symm 0 27 u34) (R.symmF u11); let u37 := R.transF2 (R.symm 2 35 u31) (R.symmF u28); let u38 := R.symm 27 5 (r4_1 hr21527 (R.symmF u11) (R.symmF u26) (R.symmF u25) (R.symmF u37) (R.symmF u17)); let u39 := R.transF1 (R.symm 5 27 u38) (R.symmF u5); let u40 := R.transF1 (R.symm 0 27 u34) (R.symmF u14); let u41 := R.symm 35 4 (r4_2 hr21448 (R.symmF u21) (R.symmF u28) (R.symmF u11) (R.symmF u40) (R.symmF u20)); let u42 := R.transF2 (R.symm 0 27 u34) (R.symmF u39); let u43 := R.transF2 (R.symm 4 35 u41) (R.symmF u4); let u44 := of_f (fun u_h => c21681 u42 u_h u43); let u45 := R.transF1 (R.symm 0 25 u44) (R.symmF u35); let u46 := of_f (fun u_h => c21731 u_h u45 u27); let u47 := R.transF1 u46 u32; let u48 := R.trans 2 35 19 u31 (R.symm 19 35 u46); let u49 := of_f (fun u_h => c21739 u36 u47 u_h); let u50 := R.transF1 (R.symm 4 19 u49) (R.symmF u0); let u51 := R.transF1 (R.symm 4 19 u49) (R.symmF u8); let u52 := R.transF2 (R.symm 2 19 u48) (R.symmF u50); let u53 := R.symm 25 13 (r4_2 hr21495 (R.symmF u19) (R.symmF u45) u16 (R.symmF u51) (R.symmF u24)); let u54 := of_f (fun u_h => c21737 u52 u33 u_h); R.transC u54 (R.symm 13 25 u53) u10
  have c21771 : R.eq 34 35 = true → False := fun a0 => let u0 := hm21437; let u1 := hm21442; let u2 := hm21451; let u3 := hm21453; let u4 := hm21481; let u5 := hm21490; let u6 := hm21508; let u7 := hm21515; let u8 := hm21529; let u9 := hm21532; let u10 := hm21547; let u11 := hm21588; let u12 := hm21591; let u13 := hm21620; let u14 := hm21640; let u15 := hm21649; let u16 := hm21654; let u17 := hm21660; let u18 := hm21661; let u19 := hm21662; let u20 := of_t (fun u_h => c21770 u_h a0); let u21 := R.transF1 (R.symm 34 35 a0) u8; let u22 := of_f (fun u_h => c21665 u20 u_h u21); let u23 := R.transF1 (R.symm 12 35 u22) u3; let u24 := R.transF1 (R.symm 12 35 u22) u13; let u25 := R.transF1 (R.symm 34 35 a0) u0; let u26 := R.transF1 (R.symm 34 35 a0) u5; let u27 := R.transF1 (R.symm 34 35 a0) u6; let u28 := of_f (fun u_h => c21758 u_h u24 u27); let u29 := of_f (fun u_h => c21752 u_h u23 u27); let u30 := R.transF1 (R.symm 2 27 u28) u1; let u31 := R.transF1 (R.symm 1 27 u29) (R.symmF u4); let u32 := R.symm 35 0 (r4_2 hr21496 (R.symmF u16) (R.symmF u26) (R.symmF u11) (R.symmF u30) (R.symmF u14)); let u33 := R.symm 35 5 (r4_2 hr21482 (R.symmF u16) (R.symmF u25) (R.symmF u10) (R.symmF u31) (R.symmF u19)); let u34 := R.transF1 (R.symm 0 35 u32) (R.symmF u12); let u35 := R.transF2 (R.symm 5 35 u33) (R.symmF u21); let u36 := R.symm 27 4 (r4_4 hr21448 (R.symmF u16) (R.symmF u25) (R.symmF u34) (R.symmF u10) (R.symmF u15)); let u37 := of_f (fun u_h => c21680 u35 u31 u_h); R.transC u36 (R.symm 13 27 u37) u7
  have c21772 : R.eq 18 35 = false → R.eq 4 35 = false → R.eq 5 27 = false → R.eq 20 35 = false → False := fun a0 a1 a2 a3 => let u0 := hm21515; let u1 := hm21532; let u2 := hm21547; let u3 := hm21649; let u4 := hm21654; let u5 := hm21661; let u6 := hm21662; let u7 := R.symm 35 5 (r4_2 hr21482 (R.symmF u4) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u6)); let u8 := R.symm 27 4 (r4_4 hr21448 (R.symmF u4) (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF u3)); let u9 := R.transF2 (R.symm 5 35 u7) (R.symmF a3); let u10 := R.transF1 (R.symm 4 27 u8) (R.symmF u0); c21680 u9 a2 u10
  have c21773 : R.eq 0 35 = true → R.eq 1 27 = true → R.eq 1 34 = true → R.eq 1 35 = false → R.eq 20 35 = false → False := fun a0 a1 _ _ a4 => let u0 := hm21439; let u1 := hm21442; let u2 := hm21481; let u3 := hm21545; let u4 := hm21547; let u5 := hm21567; let u6 := hm21591; let u7 := hm21625; let u8 := hm21635; let u9 := hm21637; let u10 := hm21644; let u11 := hm21658; let u12 := hm21659; let u13 := hm21662; let u14 := R.transF2 (R.symm 0 35 a0) (R.symmF a4); let u15 := R.transF1 (R.symm 0 35 a0) (R.symmF u6); let u16 := R.transF1 (R.symm 1 27 a1) (R.symmF u2); let u17 := of_f (fun u_h => c21772 u_h u15 u16 a4); let u18 := R.trans 0 35 18 a0 (R.symm 18 35 u17); let u19 := R.transF1 (R.symm 0 18 u18) (R.symmF u1); let u20 := R.symm 27 2 (r4_2 hr21527 (R.symmF u4) (R.symmF u16) (R.symmF u13) (R.symmF u19) (R.symmF u9)); let u21 := R.transF2 (R.symm 2 27 u20) (R.symmF u0); let u22 := R.transF1 (R.symm 18 35 u17) (R.symmF u11); let u23 := of_f (fun u_h => c21731 u22 u_h a4); let u24 := R.transF1 u23 u3; let u25 := R.transF1 u23 u8; let u26 := of_f (fun u_h => c21712 u_h u21 u24); let u27 := of_f (fun u_h => c21760 u_h u14 u25); R.transC u27 (R.symm 2 14 u26) u1
  have c21774 : R.eq 12 35 = true → R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21439; let u1 := hm21442; let u2 := hm21451; let u3 := hm21453; let u4 := hm21472; let u5 := hm21529; let u6 := hm21545; let u7 := hm21567; let u8 := hm21588; let u9 := hm21620; let u10 := hm21625; let u11 := hm21635; let u12 := hm21640; let u13 := hm21644; let u14 := hm21648; let u15 := hm21654; let u16 := hm21659; let u17 := hm21660; let u18 := of_t (fun u_h => c21771 u_h); let u19 := R.transF2 (R.symm 12 35 a0) (R.symmF u18); let u20 := R.transF1 (R.symm 12 35 a0) u3; let u21 := of_f (fun u_h => c21752 u_h u20 a1); let u22 := R.transF1 (R.symm 12 35 a0) u9; let u23 := of_f (fun u_h => c21758 u_h u22 a1); let u24 := R.transF2 (R.symm 2 27 u23) (R.symmF u0); let u25 := R.transF2 (R.symm 1 27 u21) (R.symmF u0); let u26 := R.transF1 (R.symm 2 27 u23) u1; let u27 := R.transF2 (R.symm 2 27 u23) (R.symmF u8); let u28 := R.symm 34 1 (r4_2 hr21444 (R.symmF u5) (R.symmF u19) (R.symmF u2) (R.symmF u25) (R.symmF u3)); let u29 := of_t (fun u_h => c21773 u_h u21 u28 u20 a2); let u30 := R.symm 35 16 (r4_1 hr21496 (R.symmF u15) (R.symmF u29) (R.symmF u8) (R.symmF u26) (R.symmF u12)); let u31 := R.transF1 (R.symm 16 35 u30) (R.symmF u4); let u32 := of_f (fun u_h => c21731 u31 u_h a2); let u33 := R.transF1 u32 u6; let u34 := R.transF1 u32 u11; let u35 := of_f (fun u_h => c21712 u_h u24 u33); let u36 := R.transF1 (R.symm 2 14 u35) u1; let u37 := R.transF2 u35 u27; let u38 := of_f (fun u_h => c21760 u36 u_h u34); let u39 := R.symm 19 0 (r4_4 hr21466 u14 u37 (R.symmF u36) (R.symmF u4) (R.symmF u12)); R.transC (R.symm 0 19 u39) u38 u10
  have c21775 : R.eq 16 35 = true → R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21424; let u1 := hm21439; let u2 := hm21442; let u3 := hm21446; let u4 := hm21451; let u5 := hm21453; let u6 := hm21472; let u7 := hm21489; let u8 := hm21540; let u9 := hm21545; let u10 := hm21547; let u11 := hm21562; let u12 := hm21564; let u13 := hm21567; let u14 := hm21620; let u15 := hm21625; let u16 := hm21635; let u17 := hm21637; let u18 := hm21644; let u19 := hm21649; let u20 := hm21654; let u21 := hm21659; let u22 := hm21660; let u23 := hm21662; let u24 := of_t (fun u_h => c21774 u_h a1 a2); let u25 := of_f (fun u_h => c21665 u_h u24 a2); let u26 := R.transF1 (R.symm 12 27 u25) u5; let u27 := R.transF1 (R.symm 12 27 u25) u14; let u28 := of_f (fun u_h => c21752 u26 u_h a1); let u29 := R.transF2 (R.symm 1 35 u28) (R.symmF a2); let u30 := R.transF1 (R.symm 16 35 a0) (R.symmF u6); let u31 := of_f (fun u_h => c21731 u30 u_h a2); let u32 := R.transF1 u31 u12; let u33 := R.transF1 u31 u9; let u34 := R.transF1 u31 u16; let u35 := of_f (fun u_h => c21706 u_h u29 u33); let u36 := R.transF2 u35 u26; let u37 := of_f (fun u_h => c21750 u32 u_h u36); let u38 := R.symm 27 7 (r4_2 hr21425 (R.symmF u1) (R.symmF u36) (R.symmF u8) (R.symmF u34) (R.symmF u7)); let u39 := R.transF1 (R.symm 9 27 u37) u3; let u40 := R.transF1 (R.symm 7 27 u38) u21; let u41 := R.symm 18 2 (r4_4 hr21527 (R.symmF u10) (R.symmF u39) (R.symmF u27) (R.symmF u23) (R.symmF u17)); let u42 := R.transF1 (R.symm 9 27 u37) u0; let u43 := R.transF1 (R.symm 2 18 u41) u2; c21745 u43 u40 u42
  have c21776 : R.eq 20 25 = true → R.eq 1 20 = false → R.eq 1 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 a3 => let u0 := hm21439; let u1 := hm21489; let u2 := hm21540; let u3 := hm21545; let u4 := hm21562; let u5 := hm21567; let u6 := hm21635; let u7 := R.transF1 a0 u6; let u8 := R.transF1 a0 u3; let u9 := R.symm 27 14 (r4_1 hr21425 (R.symmF u0) (R.symmF a3) (R.symmF u2) (R.symmF u7) (R.symmF u1)); let u10 := of_f (fun u_h => c21706 u_h a1 u8); R.transC u10 u9 a2
  have c21777 : R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21424; let u1 := hm21442; let u2 := hm21443; let u3 := hm21451; let u4 := hm21453; let u5 := hm21515; let u6 := hm21532; let u7 := hm21547; let u8 := hm21588; let u9 := hm21620; let u10 := hm21625; let u11 := hm21637; let u12 := hm21640; let u13 := hm21644; let u14 := hm21649; let u15 := hm21654; let u16 := hm21658; let u17 := hm21659; let u18 := hm21660; let u19 := hm21661; let u20 := of_t (fun u_h => c21775 u_h a0 a1); let u21 := of_t (fun u_h => c21774 u_h a0 a1); let u22 := of_f (fun u_h => c21665 u_h u21 a1); let u23 := R.transF1 (R.symm 12 27 u22) u4; let u24 := R.transF1 (R.symm 12 27 u22) u9; let u25 := of_f (fun u_h => c21752 u23 u_h a0); let u26 := of_f (fun u_h => c21758 u24 u_h a0); let u27 := R.transF2 (R.symm 1 35 u25) (R.symmF a1); let u28 := R.transF1 (R.symm 2 35 u26) u1; let u29 := R.symm 27 0 (r4_4 hr21496 (R.symmF u15) (R.symmF u20) (R.symmF u28) (R.symmF u8) (R.symmF u12)); let u30 := R.transF2 (R.symm 0 27 u29) (R.symmF u7); let u31 := R.transF2 (R.symm 2 35 u26) (R.symmF u2); let u32 := R.transF1 (R.symm 0 27 u29) (R.symmF u17); let u33 := of_t (fun u_h => c21776 u_h u27 u23 u32); let u34 := of_f (fun u_h => c21731 u_h u33 a1); let u35 := R.transF1 u34 u28; let u36 := of_f (fun u_h => c21739 u30 u35 u_h); let u37 := R.trans 2 35 19 u26 (R.symm 19 35 u34); let u38 := R.transF1 (R.symm 4 19 u36) (R.symmF u0); let u39 := R.transF1 (R.symm 4 19 u36) (R.symmF u5); let u40 := R.symm 25 13 (r4_2 hr21495 (R.symmF u13) (R.symmF u33) u10 (R.symmF u39) (R.symmF u19)); let u41 := R.transF1 (R.symm 13 25 u40) u6; let u42 := of_f (fun u_h => c21737 u_h u31 u41); R.transC (R.symm 2 9 u42) u37 u38
  have c21778 : R.eq 0 27 = true → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21439; let u1 := hm21494; let u2 := hm21547; let u3 := hm21564; let u4 := hm21579; let u5 := hm21591; let u6 := hm21625; let u7 := hm21635; let u8 := hm21644; let u9 := hm21648; let u10 := hm21649; let u11 := hm21658; let u12 := hm21659; let u13 := of_f (fun u_h => c21777 u_h a1); let u14 := R.transF1 (R.symm 17 35 u13) (R.symmF u1); let u15 := of_f (fun u_h => c21731 u14 u_h a1); let u16 := R.transF1 u15 u7; let u17 := R.transF2 (R.symm 0 27 a0) (R.symmF u0); let u18 := R.transF1 (R.symm 20 25 u15) u17; let u19 := of_f (fun u_h => c21760 u_h u17 u16); let u20 := R.transF2 (R.symm 0 14 u19) (R.symmF u4); let u21 := of_f (fun u_h => c21681 u20 u18 u_h); let u22 := R.transF2 (R.symm 0 27 a0) (R.symmF u2); let u23 := R.transF2 (R.symm 0 14 u19) u9; let u24 := R.transF2 (R.symm 4 25 u21) (R.symmF u8); c21739 u22 u23 u24
  have c21779 : R.eq 0 14 = true → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21439; let u1 := hm21442; let u2 := hm21446; let u3 := hm21494; let u4 := hm21540; let u5 := hm21545; let u6 := hm21547; let u7 := hm21564; let u8 := hm21567; let u9 := hm21579; let u10 := hm21591; let u11 := hm21625; let u12 := hm21637; let u13 := hm21644; let u14 := hm21649; let u15 := hm21662; let u16 := of_f (fun u_h => c21777 u_h a1); let u17 := of_t (fun u_h => c21778 u_h a1); let u18 := R.transF1 (R.symm 17 35 u16) (R.symmF u3); let u19 := of_f (fun u_h => c21731 u18 u_h a1); let u20 := R.transF1 u19 u5; let u21 := R.transF2 a0 u17; let u22 := R.transF2 (R.symm 0 14 a0) u4; let u23 := R.transF2 (R.symm 0 14 a0) (R.symmF u9); let u24 := R.transF1 (R.symm 0 14 a0) (R.symmF u1); let u25 := of_f (fun u_h => c21712 u24 u_h u20); let u26 := R.transF1 u19 u7; let u27 := of_f (fun u_h => c21750 u26 u_h u21); let u28 := R.transF1 (R.symm 20 25 u19) u22; let u29 := of_f (fun u_h => c21681 u23 u28 u_h); let u30 := R.transF2 (R.symm 2 20 u25) u0; let u31 := R.trans 2 20 25 u25 u19; let u32 := R.transF1 (R.symm 9 27 u27) u2; let u33 := R.transF1 (R.symm 4 25 u29) (R.symmF u14); let u34 := R.symm 18 2 (r4_4 hr21527 (R.symmF u6) (R.symmF u32) (R.symmF u30) (R.symmF u15) (R.symmF u12)); R.transC (R.symm 2 18 u34) u31 u33
  have c21780 : R.eq 20 35 = false → False := fun a0 => let u0 := hm21442; let u1 := hm21472; let u2 := hm21494; let u3 := hm21531; let u4 := hm21545; let u5 := hm21567; let u6 := hm21588; let u7 := hm21625; let u8 := hm21635; let u9 := hm21640; let u10 := hm21644; let u11 := hm21648; let u12 := hm21654; let u13 := hm21659; let u14 := of_f (fun u_h => c21777 u_h a0); let u15 := of_t (fun u_h => c21778 u_h a0); let u16 := of_t (fun u_h => c21779 u_h a0); let u17 := R.transF1 (R.symm 17 35 u14) (R.symmF u2); let u18 := R.transF1 (R.symm 17 35 u14) u3; let u19 := of_f (fun u_h => c21731 u17 u_h a0); let u20 := R.transF1 u19 u8; let u21 := R.transF1 u19 u4; let u22 := of_f (fun u_h => c21760 u16 u_h u20); let u23 := R.transF2 (R.symm 0 20 u22) a0; let u24 := R.transF2 (R.symm 0 20 u22) (R.symmF u7); let u25 := R.transF1 (R.symm 0 20 u22) (R.symmF u0); let u26 := R.symm 35 16 (r4_1 hr21496 (R.symmF u12) (R.symmF u23) (R.symmF u6) (R.symmF u15) (R.symmF u9)); let u27 := r4_1 hr21466 u11 (R.symmF u16) (R.symmF u1) (R.symmF u24) (R.symmF u9); let u28 := of_f (fun u_h => c21712 u_h u25 u21); let u29 := R.transF1 u26 u18; R.transC u28 u27 u29
  exact let u0 := hm21442; let u1 := hm21443; let u2 := hm21498; let u3 := hm21509; let u4 := hm21515; let u5 := hm21532; let u6 := hm21540; let u7 := hm21564; let u8 := hm21568; let u9 := hm21575; let u10 := hm21591; let u11 := hm21595; let u12 := hm21612; let u13 := hm21620; let u14 := hm21625; let u15 := hm21630; let u16 := hm21637; let u17 := hm21644; let u18 := hm21648; let u19 := hm21661; let u20 := of_f (fun u_h => c21780 u_h); let u21 := R.transF2 (R.symm 20 35 u20) (R.symmF u1); let u22 := R.transF1 (R.symm 20 35 u20) u14; let u23 := R.transF1 (R.symm 20 35 u20) u6; let u24 := R.symm 26 19 (r4_4 hr21471 (R.symmF u8) (R.symmF u23) (R.symmF u22) (R.symmF u12) u18); let u25 := R.transF1 u24 u3; let u26 := R.transF1 u24 u11; let u27 := R.transF1 u24 u15; let u28 := R.symm 25 13 (r4_2 hr21495 (R.symmF u17) (R.symmF u21) u14 (R.symmF u25) (R.symmF u19)); let u29 := of_f (fun u_h => c21702 u26 u_h u21); let u30 := R.symm 25 11 (r4_2 hr21463 (R.symmF u17) (R.symmF u21) u14 (R.symmF u27) (R.symmF u2)); let u31 := R.transF1 (R.symm 13 25 u28) u4; let u32 := R.transF1 (R.symm 13 25 u28) u5; let u33 := R.transF1 (R.symm 12 25 u29) u13; let u34 := R.transF1 (R.symm 11 25 u30) u9; let u35 := of_f (fun u_h => c21737 u_h u33 u32); let u36 := of_f (fun u_h => c21681 u_h u34 u31); R.transC u36 (R.symm 2 9 u35) u0

theorem bad24_188 : ¬ PathGood 2 4 (codeToTourney 9 524800) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 524800 c
  have hm21439 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm21450 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm21686 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21693 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm21478 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm21559 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm21694 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm21467 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm21634 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm21673 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm21652 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm21671 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm21443 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21690 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm21442 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21557 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm21562 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm21505 : R.eq 24 35 = false := R.symmF (hm2_of hnomono 8 7 3 rfl)
  have hm21535 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm21616 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm21513 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm21498 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm21607 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21665 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm21452 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm21645 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm21676 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm21660 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21691 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21620 : R.eq 23 35 = false := R.symmF (hm2_of hnomono 8 7 2 rfl)
  have hm21623 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm21549 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm21692 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm21539 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm21520 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm21514 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm21438 : R.eq 18 34 = false := R.symmF (hm2_of hnomono 8 6 3 rfl)
  have hm21489 : R.eq 16 34 = false := R.symmF (hm2_of hnomono 8 6 1 rfl)
  have hm21512 : R.eq 17 34 = false := R.symmF (hm2_of hnomono 8 6 2 rfl)
  have hm21536 : R.eq 20 34 = false := R.symmF (hm2_of hnomono 8 6 5 rfl)
  have hm21541 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm21604 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm21499 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm21527 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm21575 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm21580 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm21581 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21589 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21633 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm21656 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm21675 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm21630 : R.eq 1 23 = false := R.symmF (hm2_of hnomono 7 2 0 rfl)
  have hm21488 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm21614 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm21647 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm21662 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm21493 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm21552 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hr21447 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 12 = false → R.eq 27 20 = false → R.eq 27 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 8 7 6 5 2 rfl
  have hr21476 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 13 = false → R.eq 27 20 = false → R.eq 27 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 8 7 6 5 3 rfl
  have hr21517 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 1 = false → R.eq 18 5 = false → R.eq 18 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 7 6 3 2 0 rfl
  have hr21522 : R.eq 13 9 = false → R.eq 13 19 = false → R.eq 13 16 = false → R.eq 9 19 = false → R.eq 9 16 = false → R.eq 19 16 = false → False := hr4_of hnorain 5 3 4 6 1 rfl
  have hr21554 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 12 = false → R.eq 19 20 = false → R.eq 19 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 7 4 6 5 2 rfl
  have hr21558 : R.eq 35 25 = false → R.eq 35 19 = false → R.eq 35 18 = false → R.eq 25 19 = false → R.eq 25 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 8 7 4 6 3 rfl
  have hr21570 : R.eq 25 8 = false → R.eq 25 2 = false → R.eq 25 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 4 2 1 0 rfl
  have hr21577 : R.eq 35 24 = false → R.eq 35 9 = false → R.eq 35 8 = false → R.eq 24 9 = false → R.eq 24 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 8 7 3 4 2 rfl
  have hr21578 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 5 3 4 2 rfl
  have hr21584 : R.eq 35 24 = false → R.eq 35 4 = false → R.eq 35 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 8 7 3 1 0 rfl
  have hr21586 : R.eq 25 19 = false → R.eq 25 16 = false → R.eq 25 0 = false → R.eq 19 16 = false → R.eq 19 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 7 4 6 1 0 rfl
  have hr21610 : R.eq 19 20 = false → R.eq 19 12 = false → R.eq 19 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 4 6 5 2 0 rfl
  have hr21612 : R.eq 35 25 = false → R.eq 35 19 = false → R.eq 35 20 = false → R.eq 25 19 = false → R.eq 25 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 8 7 4 6 5 rfl
  have hr21617 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr21627 : R.eq 19 18 = false → R.eq 19 4 = false → R.eq 19 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 6 3 1 0 rfl
  have hr21650 : R.eq 35 25 = false → R.eq 35 7 = false → R.eq 35 0 = false → R.eq 25 7 = false → R.eq 25 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 8 7 4 1 0 rfl
  have hr21653 : R.eq 35 23 = false → R.eq 35 2 = false → R.eq 35 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 8 7 2 1 0 rfl
  have hr21655 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 1 = false → R.eq 27 17 = false → R.eq 27 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 8 7 6 2 0 rfl
  have hr21664 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 2 = false → R.eq 27 17 = false → R.eq 27 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 8 7 6 2 1 rfl
  have hr21674 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr21683 : R.eq 35 24 = false → R.eq 35 5 = false → R.eq 35 1 = false → R.eq 24 5 = false → R.eq 24 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 8 7 3 2 0 rfl
  have hr21689 : R.eq 35 25 = false → R.eq 35 8 = false → R.eq 35 2 = false → R.eq 25 8 = false → R.eq 25 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 8 7 4 2 1 rfl
  have hr21496 : R.eq 35 27 = false → R.eq 35 16 = false → R.eq 35 0 = false → R.eq 27 16 = false → R.eq 27 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 8 7 6 1 0 rfl
  have hr21480 : R.eq 35 27 = false → R.eq 35 18 = false → R.eq 35 5 = false → R.eq 27 18 = false → R.eq 27 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 8 7 6 3 2 rfl
  have hr21448 : R.eq 35 27 = false → R.eq 35 18 = false → R.eq 35 4 = false → R.eq 27 18 = false → R.eq 27 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 8 7 6 3 1 rfl
  have hr21482 : R.eq 19 20 = false → R.eq 19 11 = false → R.eq 19 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 4 6 5 1 0 rfl
  have hr21466 : R.eq 35 26 = false → R.eq 35 14 = false → R.eq 35 19 = false → R.eq 26 14 = false → R.eq 26 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 8 7 5 4 6 rfl
  have hr21446 : R.eq 34 20 = false → R.eq 34 12 = false → R.eq 34 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 8 6 5 2 0 rfl
  have hr21613 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 3 4 1 0 rfl
  have hr21494 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 13 = false → R.eq 19 20 = false → R.eq 19 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 7 4 6 5 3 rfl
  have hr21460 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 11 = false → R.eq 19 20 = false → R.eq 19 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 7 4 6 5 1 rfl
  have hr21451 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 7 = false → R.eq 13 9 = false → R.eq 13 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 7 5 3 4 1 rfl
  have c21697 : R.eq 12 27 = false → R.eq 12 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21439; let u1 := hm21450; let u2 := hm21686; hr21447 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21706 : R.eq 13 27 = false → R.eq 13 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21439; let u1 := hm21686; let u2 := hm21693; hr21476 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21718 : R.eq 1 18 = false → R.eq 1 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm21478; let u1 := hm21559; let u2 := hm21694; hr21517 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21719 : R.eq 9 16 = false → R.eq 13 16 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm21467; let u1 := hm21634; let u2 := hm21673; hr21522 (R.symmF u1) a2 a1 u2 a0 (R.symmF u0)
  have c21736 : R.eq 12 19 = false → R.eq 12 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm21450; let u1 := hm21652; let u2 := hm21671; hr21554 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c21739 : R.eq 18 25 = false → R.eq 18 35 = false → R.eq 19 35 = false → False := fun a0 a1 a2 => let u0 := hm21443; let u1 := hm21671; let u2 := hm21690; hr21558 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21744 : R.eq 0 8 = false → R.eq 0 25 = false → R.eq 2 25 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21557; let u2 := hm21562; hr21570 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21748 : R.eq 8 24 = false → R.eq 8 35 = false → R.eq 9 35 = false → False := fun a0 a1 a2 => let u0 := hm21505; let u1 := hm21535; let u2 := hm21616; hr21577 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21749 : R.eq 8 13 = false → R.eq 8 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm21513; let u1 := hm21535; let u2 := hm21634; hr21578 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21753 : R.eq 0 24 = false → R.eq 0 35 = false → R.eq 4 35 = false → False := fun a0 a1 a2 => let u0 := hm21498; let u1 := hm21505; let u2 := hm21607; hr21584 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21754 : R.eq 0 19 = false → R.eq 0 25 = false → R.eq 16 25 = false → False := fun a0 a1 a2 => let u0 := hm21467; let u1 := hm21665; let u2 := hm21671; hr21586 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21771 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm21450; let u1 := hm21452; let u2 := hm21652; hr21610 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c21773 : R.eq 19 35 = false → R.eq 20 25 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21443; let u1 := hm21652; let u2 := hm21671; hr21612 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c21775 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21450; let u2 := hm21645; hr21617 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21782 : R.eq 0 18 = false → R.eq 0 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm21607; let u1 := hm21676; let u2 := hm21690; hr21627 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21796 : R.eq 0 25 = false → R.eq 0 35 = false → R.eq 7 35 = false → False := fun a0 a1 a2 => let u0 := hm21443; let u1 := hm21660; let u2 := hm21691; hr21650 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21797 : R.eq 0 23 = false → R.eq 0 35 = false → R.eq 2 35 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21620; let u2 := hm21623; hr21653 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21798 : R.eq 1 27 = false → R.eq 1 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21549; let u1 := hm21686; let u2 := hm21692; hr21655 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21804 : R.eq 2 27 = false → R.eq 2 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21539; let u1 := hm21686; let u2 := hm21692; hr21664 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21809 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm21520; let u1 := hm21652; let u2 := hm21693; hr21674 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c21816 : R.eq 1 24 = false → R.eq 1 35 = false → R.eq 5 35 = false → False := fun a0 a1 a2 => let u0 := hm21478; let u1 := hm21505; let u2 := hm21514; hr21683 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21820 : R.eq 2 25 = false → R.eq 2 35 = false → R.eq 8 35 = false → False := fun a0 a1 a2 => let u0 := hm21443; let u1 := hm21557; let u2 := hm21562; hr21689 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21822 : R.eq 12 27 = true → R.eq 34 35 = true → False := fun a0 a1 => let u0 := hm21438; let u1 := hm21442; let u2 := hm21452; let u3 := hm21489; let u4 := hm21512; let u5 := hm21514; let u6 := hm21520; let u7 := hm21536; let u8 := hm21541; let u9 := hm21559; let u10 := hm21604; let u11 := hm21607; let u12 := hm21645; let u13 := hm21665; let u14 := hm21686; let u15 := hm21692; let u16 := hm21693; let u17 := hm21694; let u18 := R.transF1 (R.symm 12 27 a0) u2; let u19 := R.transF1 (R.symm 12 27 a0) u12; let u20 := R.transF1 (R.symm 34 35 a1) u7; let u21 := R.transF1 (R.symm 34 35 a1) u0; let u22 := R.transF1 (R.symm 34 35 a1) u3; let u23 := R.transF1 (R.symm 34 35 a1) u4; let u24 := of_f (fun u_h => c21798 u18 u_h u23); let u25 := of_f (fun u_h => c21804 u19 u_h u23); let u26 := R.transF2 (R.symm 1 35 u24) (R.symmF u21); let u27 := R.transF1 (R.symm 2 35 u25) u1; let u28 := of_f (fun u_h => c21718 u26 u18 u_h); let u29 := R.symm 27 0 (r4_4 hr21496 (R.symmF u14) (R.symmF u22) (R.symmF u27) (R.symmF u10) (R.symmF u13)); let u30 := R.transF1 (R.symm 5 27 u28) (R.symmF u8); let u31 := R.transF1 (R.symm 5 27 u28) (R.symmF u5); let u32 := of_f (fun u_h => c21706 u30 u_h u20); let u33 := R.transF2 (R.symm 0 27 u29) (R.symmF u31); let u34 := R.transF1 (R.symm 13 35 u32) u6; c21753 u33 u27 u34
  have c21823 : R.eq 34 35 = true → False := fun a0 => let u0 := hm21438; let u1 := hm21442; let u2 := hm21450; let u3 := hm21452; let u4 := hm21478; let u5 := hm21489; let u6 := hm21512; let u7 := hm21520; let u8 := hm21536; let u9 := hm21541; let u10 := hm21559; let u11 := hm21604; let u12 := hm21607; let u13 := hm21645; let u14 := hm21665; let u15 := hm21676; let u16 := hm21686; let u17 := hm21692; let u18 := hm21693; let u19 := hm21694; let u20 := of_t (fun u_h => c21822 u_h a0); let u21 := R.transF1 (R.symm 34 35 a0) u8; let u22 := of_f (fun u_h => c21697 u20 u_h u21); let u23 := R.transF1 (R.symm 12 35 u22) u3; let u24 := R.transF1 (R.symm 12 35 u22) u13; let u25 := R.transF1 (R.symm 34 35 a0) u0; let u26 := R.transF1 (R.symm 34 35 a0) u5; let u27 := R.transF1 (R.symm 34 35 a0) u6; let u28 := of_f (fun u_h => c21798 u_h u23 u27); let u29 := of_f (fun u_h => c21804 u_h u24 u27); let u30 := R.transF1 (R.symm 1 27 u28) (R.symmF u4); let u31 := R.transF1 (R.symm 2 27 u29) u1; let u32 := R.symm 35 5 (r4_2 hr21480 (R.symmF u16) (R.symmF u25) (R.symmF u10) (R.symmF u30) (R.symmF u19)); let u33 := R.symm 35 0 (r4_2 hr21496 (R.symmF u16) (R.symmF u26) (R.symmF u11) (R.symmF u31) (R.symmF u14)); let u34 := R.transF1 (R.symm 5 35 u32) (R.symmF u9); let u35 := R.transF1 (R.symm 0 35 u33) (R.symmF u12); let u36 := of_f (fun u_h => c21706 u_h u34 u21); let u37 := R.symm 27 4 (r4_4 hr21448 (R.symmF u16) (R.symmF u25) (R.symmF u35) (R.symmF u10) (R.symmF u15)); R.transC u37 (R.symm 13 27 u36) u7
  have c21824 : R.eq 18 35 = false → R.eq 4 35 = false → R.eq 5 27 = false → R.eq 20 35 = false → False := fun a0 a1 a2 a3 => let u0 := hm21520; let u1 := hm21541; let u2 := hm21559; let u3 := hm21676; let u4 := hm21686; let u5 := hm21693; let u6 := hm21694; let u7 := R.symm 27 4 (r4_4 hr21448 (R.symmF u4) (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF u3)); let u8 := R.symm 35 5 (r4_2 hr21480 (R.symmF u4) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u6)); let u9 := R.transF1 (R.symm 4 27 u7) (R.symmF u0); let u10 := of_f (fun u_h => c21706 u9 u_h a3); R.transC u8 (R.symm 13 35 u10) u1
  have c21825 : R.eq 0 35 = true → R.eq 1 34 = true → R.eq 1 35 = false → R.eq 5 27 = false → R.eq 20 35 = false → False := fun a0 _ a2 a3 a4 => let u0 := hm21499; let u1 := hm21527; let u2 := hm21575; let u3 := hm21580; let u4 := hm21581; let u5 := hm21589; let u6 := hm21607; let u7 := hm21616; let u8 := hm21633; let u9 := hm21652; let u10 := hm21656; let u11 := hm21675; let u12 := hm21690; let u13 := hm21694; let u14 := R.transF2 (R.symm 0 35 a0) (R.symmF a4); let u15 := R.transF1 (R.symm 0 35 a0) (R.symmF u6); let u16 := of_f (fun u_h => c21824 u_h u15 a3 a4); let u17 := R.transF1 (R.symm 18 35 u16) u13; let u18 := R.transF1 (R.symm 18 35 u16) (R.symmF u12); let u19 := R.transF1 (R.symm 18 35 u16) u1; let u20 := of_f (fun u_h => c21816 u_h a2 u17); let u21 := R.transF2 (R.symm 0 35 a0) (R.symmF u18); let u22 := R.transF1 (R.symm 1 24 u20) (R.symmF u2); let u23 := R.symm 19 11 (r4_1 hr21482 u9 (R.symmF u21) (R.symmF u0) (R.symmF u14) (R.symmF u5)); let u24 := of_f (fun u_h => c21748 u22 u_h u19); let u25 := R.transF2 u23 u10; let u26 := R.transF1 (R.symm 8 35 u24) (R.symmF u3); hr21466 (R.symmF u4) (R.symmF u26) (R.symmF u18) (R.symmF u8) (R.symmF u25) u11
  have c21826 : R.eq 12 35 = true → R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21439; let u1 := hm21442; let u2 := hm21443; let u3 := hm21450; let u4 := hm21452; let u5 := hm21467; let u6 := hm21478; let u7 := hm21513; let u8 := hm21536; let u9 := hm21580; let u10 := hm21581; let u11 := hm21604; let u12 := hm21607; let u13 := hm21630; let u14 := hm21633; let u15 := hm21645; let u16 := hm21652; let u17 := hm21665; let u18 := hm21671; let u19 := hm21675; let u20 := hm21686; let u21 := hm21692; let u22 := hm21693; let u23 := hm21694; let u24 := of_t (fun u_h => c21823 u_h); let u25 := R.transF2 (R.symm 12 35 a0) (R.symmF u24); let u26 := R.transF1 (R.symm 12 35 a0) u4; let u27 := of_f (fun u_h => c21798 u_h u26 a1); let u28 := R.transF1 (R.symm 1 27 u27) (R.symmF u6); let u29 := R.transF1 (R.symm 12 35 a0) u15; let u30 := of_f (fun u_h => c21804 u_h u29 a1); let u31 := R.transF2 (R.symm 1 27 u27) (R.symmF u0); let u32 := R.transF1 (R.symm 2 27 u30) u1; let u33 := R.transF2 (R.symm 2 27 u30) (R.symmF u0); let u34 := R.symm 34 1 (r4_2 hr21446 (R.symmF u8) (R.symmF u25) (R.symmF u3) (R.symmF u31) (R.symmF u4)); let u35 := of_t (fun u_h => c21825 u_h u34 u26 u28 a2); let u36 := of_f (fun u_h => c21797 u_h u35 u29); let u37 := R.symm 35 16 (r4_1 hr21496 (R.symmF u20) (R.symmF u35) (R.symmF u11) (R.symmF u32) (R.symmF u17)); let u38 := R.transF1 a0 u35; let u39 := of_f (fun u_h => c21775 u38 u_h u33); let u40 := R.transF2 (R.symm 0 20 u39) (R.symmF u16); let u41 := R.transF2 (R.symm 16 35 u37) (R.symmF u2); let u42 := of_f (fun u_h => c21754 u40 u_h u41); let u43 := R.transF1 (R.symm 0 25 u42) (R.symmF u1); let u44 := of_f (fun u_h => c21820 u43 u29 u_h); let u45 := R.transF1 (R.symm 8 35 u44) (R.symmF u9); let u46 := R.transF1 (R.symm 16 35 u37) (R.symmF u5); let u47 := R.symm 26 19 (r4_4 hr21466 (R.symmF u10) (R.symmF u45) (R.symmF u46) (R.symmF u14) u19); let u48 := R.transF1 u47 u7; let u49 := R.transF1 (R.symm 0 20 u39) (R.symmF u12); let u50 := of_f (fun u_h => c21809 u_h u49 u48); let u51 := R.transF2 (R.symm 4 19 u50) u46; let u52 := of_f (fun u_h => c21824 u_h u51 u28 a2); let u53 := of_f (fun u_h => c21753 u_h u35 u51); let u54 := R.transF1 (R.symm 18 35 u52) u23; let u55 := R.trans 23 0 24 (R.symm 0 23 u36) u53; let u56 := of_f (fun u_h => c21816 u_h u26 u54); R.transC u56 (R.symm 23 24 u55) u13
  have c21827 : R.eq 5 27 = false → R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21450; let u2 := hm21452; let u3 := hm21488; let u4 := hm21527; let u5 := hm21557; let u6 := hm21559; let u7 := hm21575; let u8 := hm21581; let u9 := hm21607; let u10 := hm21614; let u11 := hm21616; let u12 := hm21633; let u13 := hm21645; let u14 := hm21652; let u15 := hm21660; let u16 := hm21675; let u17 := hm21676; let u18 := hm21686; let u19 := hm21690; let u20 := hm21691; let u21 := hm21692; let u22 := hm21694; let u23 := of_t (fun u_h => c21826 u_h a1 a2); let u24 := of_f (fun u_h => c21697 u_h u23 a2); let u25 := R.transF1 (R.symm 12 27 u24) u2; let u26 := of_f (fun u_h => c21798 u25 u_h a1); let u27 := R.transF1 (R.symm 1 35 u26) (R.symmF u7); let u28 := R.transF1 (R.symm 12 27 u24) u13; let u29 := of_f (fun u_h => c21804 u28 u_h a1); let u30 := R.transF1 (R.symm 2 35 u29) u0; let u31 := of_f (fun u_h => c21718 u_h u25 a0); let u32 := R.transF2 (R.symm 1 35 u26) (R.symmF a2); let u33 := R.trans 18 1 35 (R.symm 1 18 u31) u26; let u34 := R.transF1 (R.symm 18 35 u33) u4; let u35 := of_f (fun u_h => c21748 u_h u27 u34); let u36 := R.transF2 (R.symm 1 18 u31) u19; let u37 := R.transF1 (R.symm 18 35 u33) u17; let u38 := of_f (fun u_h => c21753 u_h u30 u37); let u39 := R.trans 0 24 8 u38 (R.symm 8 24 u35); let u40 := R.transF2 (R.symm 0 8 u39) u5; let u41 := of_f (fun u_h => c21796 u40 u30 u_h); let u42 := R.transF1 (R.symm 7 35 u41) (R.symmF u3); let u43 := R.transF1 (R.symm 18 35 u33) (R.symmF u19); let u44 := R.symm 26 19 (r4_4 hr21466 (R.symmF u8) (R.symmF u42) (R.symmF u43) (R.symmF u12) u16); let u45 := R.transF1 u44 u10; c21771 u36 u32 u45
  have c21828 : R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21442; let u1 := hm21443; let u2 := hm21450; let u3 := hm21478; let u4 := hm21505; let u5 := hm21514; let u6 := hm21520; let u7 := hm21541; let u8 := hm21557; let u9 := hm21575; let u10 := hm21604; let u11 := hm21607; let u12 := hm21616; let u13 := hm21634; let u14 := hm21645; let u15 := hm21647; let u16 := hm21652; let u17 := hm21660; let u18 := hm21662; let u19 := hm21665; let u20 := hm21671; let u21 := hm21686; let u22 := hm21691; let u23 := hm21692; let u24 := hm21693; let u25 := of_f (fun u_h => c21827 u_h a0 a1); let u26 := of_t (fun u_h => c21826 u_h a0 a1); let u27 := R.transF1 (R.symm 5 27 u25) u3; let u28 := R.transF1 (R.symm 5 27 u25) (R.symmF u7); let u29 := R.transF1 (R.symm 5 27 u25) (R.symmF u5); let u30 := R.transF1 (R.symm 5 27 u25) u18; let u31 := of_f (fun u_h => c21697 u_h u26 a1); let u32 := of_f (fun u_h => c21798 u27 u_h a0); let u33 := of_f (fun u_h => c21706 u28 u_h a1); let u34 := of_f (fun u_h => c21804 u30 u_h a0); let u35 := R.transF2 (R.symm 12 27 u31) (R.symmF u29); let u36 := R.transF2 (R.symm 1 35 u32) (R.symmF u4); let u37 := R.transF1 (R.symm 1 35 u32) (R.symmF u9); let u38 := R.trans 1 35 13 u32 (R.symm 13 35 u33); let u39 := R.transF2 (R.symm 13 35 u33) (R.symmF u1); let u40 := R.transF1 (R.symm 13 35 u33) u6; let u41 := R.transF1 (R.symm 13 35 u33) u13; let u42 := of_f (fun u_h => c21748 u_h u37 u41); let u43 := R.transF1 (R.symm 2 35 u34) u0; let u44 := of_f (fun u_h => c21753 u_h u43 u40); let u45 := R.transF2 (R.symm 2 35 u34) (R.symmF a1); let u46 := R.transF2 (R.symm 0 24 u44) (R.symmF u35); let u47 := R.transF2 (R.symm 0 24 u44) (R.symmF u36); let u48 := R.transF1 (R.symm 1 13 u38) u47; let u49 := R.trans 0 24 8 u44 (R.symm 8 24 u42); let u50 := R.transF2 (R.symm 0 24 u44) (R.symmF u12); let u51 := R.transF2 (R.symm 0 24 u44) u29; let u52 := of_f (fun u_h => c21775 u46 u_h u45); let u53 := R.symm 13 7 (r4_1 hr21613 (R.symmF u13) (R.symmF u48) (R.symmF u15) (R.symmF u50) (R.symmF u22)); let u54 := R.transF2 (R.symm 0 8 u49) u8; let u55 := of_f (fun u_h => c21796 u54 u43 u_h); let u56 := R.symm 35 16 (r4_1 hr21496 (R.symmF u21) (R.symmF u43) (R.symmF u10) (R.symmF u51) (R.symmF u19)); let u57 := R.transF2 (R.symm 0 20 u52) (R.symmF u16); let u58 := of_f (fun u_h => c21754 u57 u54 u_h); let u59 := R.transF1 u58 u39; let u60 := R.transF2 (R.symm 7 13 u53) u59; R.transC u55 (R.symm 16 35 u56) u60
  have c21829 : R.eq 5 27 = true → R.eq 0 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21488; let u2 := hm21493; let u3 := hm21513; let u4 := hm21539; let u5 := hm21549; let u6 := hm21580; let u7 := hm21581; let u8 := hm21607; let u9 := hm21630; let u10 := hm21633; let u11 := hm21660; let u12 := hm21675; let u13 := hm21686; let u14 := hm21691; let u15 := hm21693; let u16 := of_f (fun u_h => c21828 u_h a2); let u17 := R.transF1 (R.symm 17 35 u16) u5; let u18 := R.transF1 (R.symm 17 35 u16) (R.symmF u2); let u19 := R.transF1 (R.symm 17 35 u16) u4; let u20 := of_f (fun u_h => c21797 u_h a1 u19); let u21 := R.transF2 (R.symm 5 27 a0) u13; let u22 := of_f (fun u_h => c21816 u_h u17 u21); let u23 := R.transF1 (R.symm 1 24 u22) (R.symmF u9); let u24 := R.transF2 (R.symm 0 23 u20) u23; let u25 := of_f (fun u_h => c21753 u24 a1 u_h); let u26 := R.transF2 (R.symm 4 35 u25) (R.symmF a2); let u27 := R.transF2 (R.symm 4 35 u25) (R.symmF u18); let u28 := of_f (fun u_h => c21809 u27 u26 u_h); let u29 := R.transF2 u28 u3; let u30 := R.symm 35 14 (r4_1 hr21466 (R.symmF u7) (R.symmF u18) (R.symmF u10) (R.symmF u29) u12); let u31 := R.transF1 (R.symm 14 35 u30) u1; let u32 := R.transF1 (R.symm 14 35 u30) u6; let u33 := of_f (fun u_h => c21796 u_h a1 u31); let u34 := of_f (fun u_h => c21820 u_h u19 u32); R.transC u33 (R.symm 2 25 u34) u0
  have c21830 : R.eq 4 35 = false → R.eq 0 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21539; let u1 := hm21549; let u2 := hm21607; let u3 := hm21630; let u4 := hm21694; let u5 := of_f (fun u_h => c21828 u_h a2); let u6 := R.transF1 (R.symm 17 35 u5) u1; let u7 := R.transF1 (R.symm 17 35 u5) u0; let u8 := of_f (fun u_h => c21753 u_h a1 a0); let u9 := of_t (fun u_h => c21829 u_h a1 a2); let u10 := of_f (fun u_h => c21797 u_h a1 u7); let u11 := R.trans 23 0 24 (R.symm 0 23 u10) u8; let u12 := of_f (fun u_h => c21824 u_h a0 u9 a2); let u13 := R.transF1 (R.symm 18 35 u12) u4; let u14 := of_f (fun u_h => c21816 u_h u6 u13); R.transC u14 (R.symm 23 24 u11) u3
  have c21831 : R.eq 0 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21442; let u1 := hm21488; let u2 := hm21493; let u3 := hm21513; let u4 := hm21539; let u5 := hm21580; let u6 := hm21581; let u7 := hm21633; let u8 := hm21660; let u9 := hm21675; let u10 := hm21691; let u11 := hm21693; let u12 := of_f (fun u_h => c21828 u_h a1); let u13 := R.transF1 (R.symm 17 35 u12) (R.symmF u2); let u14 := of_f (fun u_h => c21830 u_h a0 a1); let u15 := R.transF1 (R.symm 17 35 u12) u4; let u16 := R.transF2 (R.symm 4 35 u14) (R.symmF a1); let u17 := R.transF2 (R.symm 4 35 u14) (R.symmF u13); let u18 := of_f (fun u_h => c21809 u17 u16 u_h); let u19 := R.transF2 u18 u3; let u20 := R.symm 35 14 (r4_1 hr21466 (R.symmF u6) (R.symmF u13) (R.symmF u7) (R.symmF u19) u9); let u21 := R.transF1 (R.symm 14 35 u20) u5; let u22 := R.transF1 (R.symm 14 35 u20) u1; let u23 := of_f (fun u_h => c21820 u_h u15 u21); let u24 := of_f (fun u_h => c21796 u_h a0 u22); R.transC u24 (R.symm 2 25 u23) u0
  have c21832 : R.eq 18 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21443; let u1 := hm21493; let u2 := hm21520; let u3 := hm21527; let u4 := hm21634; let u5 := hm21652; let u6 := hm21665; let u7 := hm21671; let u8 := hm21673; let u9 := hm21676; let u10 := hm21690; let u11 := hm21693; let u12 := of_f (fun u_h => c21828 u_h a1); let u13 := of_f (fun u_h => c21831 u_h a1); let u14 := R.transF1 (R.symm 17 35 u12) (R.symmF u1); let u15 := R.transF2 (R.symm 0 35 u13) (R.symmF u14); let u16 := of_f (fun u_h => c21739 u_h a0 u14); let u17 := R.transF2 (R.symm 0 35 u13) (R.symmF a0); let u18 := R.transF2 (R.symm 0 35 u13) (R.symmF u0); let u19 := of_f (fun u_h => c21773 u14 u_h a1); let u20 := of_f (fun u_h => c21754 u15 u18 u_h); let u21 := R.transF1 (R.symm 18 25 u16) u3; let u22 := of_f (fun u_h => c21782 u17 u15 u_h); let u23 := R.transF1 (R.symm 20 25 u19) u11; let u24 := R.transF1 u20 u23; let u25 := R.transF1 u20 u21; let u26 := R.transF1 (R.symm 4 19 u22) (R.symmF u2); c21719 u25 u24 u26
  have c21833 : R.eq 20 35 = false → False := fun a0 => let u0 := hm21493; let u1 := hm21499; let u2 := hm21527; let u3 := hm21549; let u4 := hm21575; let u5 := hm21580; let u6 := hm21581; let u7 := hm21589; let u8 := hm21616; let u9 := hm21633; let u10 := hm21652; let u11 := hm21656; let u12 := hm21675; let u13 := hm21694; let u14 := of_f (fun u_h => c21828 u_h a0); let u15 := of_f (fun u_h => c21831 u_h a0); let u16 := of_f (fun u_h => c21832 u_h a0); let u17 := R.transF1 (R.symm 17 35 u14) u3; let u18 := R.transF1 (R.symm 17 35 u14) (R.symmF u0); let u19 := R.transF2 (R.symm 0 35 u15) (R.symmF a0); let u20 := R.transF2 (R.symm 0 35 u15) (R.symmF u18); let u21 := R.transF1 (R.symm 18 35 u16) u13; let u22 := R.transF1 (R.symm 18 35 u16) u2; let u23 := of_f (fun u_h => c21816 u_h u17 u21); let u24 := R.symm 19 11 (r4_1 hr21482 u10 (R.symmF u20) (R.symmF u1) (R.symmF u19) (R.symmF u7)); let u25 := R.transF2 u24 u11; let u26 := R.symm 35 14 (r4_1 hr21466 (R.symmF u6) (R.symmF u18) (R.symmF u9) (R.symmF u25) u12); let u27 := R.transF1 (R.symm 1 24 u23) (R.symmF u4); let u28 := R.transF1 (R.symm 14 35 u26) u5; c21748 u27 u28 u22
  exact let u0 := hm21443; let u1 := hm21499; let u2 := hm21513; let u3 := hm21552; let u4 := hm21557; let u5 := hm21581; let u6 := hm21589; let u7 := hm21614; let u8 := hm21633; let u9 := hm21634; let u10 := hm21645; let u11 := hm21647; let u12 := hm21652; let u13 := hm21656; let u14 := hm21660; let u15 := hm21671; let u16 := hm21673; let u17 := hm21675; let u18 := hm21691; let u19 := hm21693; let u20 := of_f (fun u_h => c21833 u_h); let u21 := R.transF2 (R.symm 20 35 u20) (R.symmF u0); let u22 := R.transF1 (R.symm 20 35 u20) u12; let u23 := R.transF1 (R.symm 20 35 u20) u3; let u24 := R.symm 26 19 (r4_4 hr21466 (R.symmF u5) (R.symmF u23) (R.symmF u22) (R.symmF u8) u17); let u25 := R.transF1 u24 u2; let u26 := R.transF1 (R.symm 19 26 u24) u16; let u27 := R.transF1 u24 u13; let u28 := R.transF1 u24 u7; let u29 := R.symm 25 13 (r4_2 hr21494 (R.symmF u15) (R.symmF u21) u12 (R.symmF u25) (R.symmF u19)); let u30 := R.symm 25 11 (r4_2 hr21460 (R.symmF u15) (R.symmF u21) u12 (R.symmF u27) (R.symmF u1)); let u31 := of_f (fun u_h => c21736 u28 u_h u21); let u32 := R.transF1 u29 u14; let u33 := R.transF1 u29 u4; let u34 := R.transF1 (R.symm 11 25 u30) u6; let u35 := R.transF1 (R.symm 12 25 u31) u10; let u36 := R.symm 26 7 (r4_2 hr21451 (R.symmF u2) (R.symmF u26) (R.symmF u9) (R.symmF u32) (R.symmF u11)); let u37 := of_f (fun u_h => c21749 u33 u_h u26); let u38 := of_f (fun u_h => c21744 u_h u34 u35); let u39 := R.transF1 (R.symm 7 26 u36) u18; R.transC u38 u37 u39

theorem bad24_189 : ¬ PathGood 2 4 (codeToTourney 9 524832) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 524832 c
  have hm21444 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm21517 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm21526 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm21452 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21584 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm21713 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm21459 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm21476 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm21727 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21478 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm21568 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21681 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm21512 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm21611 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21625 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm21425 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm21566 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm21553 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm21463 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm21509 : R.eq 24 35 = false := R.symmF (hm2_of hnomono 8 7 3 rfl)
  have hm21548 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm21620 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21670 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm21447 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm21559 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm21430 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm21556 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm21494 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm21644 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21546 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm21675 : R.eq 14 33 = false := R.symmF (hm2_of hnomono 8 5 4 rfl)
  have hm21640 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm21679 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm21484 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm21492 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21505 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm21522 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm21531 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm21532 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm21628 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm21630 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm21656 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm21667 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm21672 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm21719 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21437 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm21604 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm21433 : R.eq 11 33 = false := R.symmF (hm2_of hnomono 8 5 1 rfl)
  have hm21513 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm21715 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm21485 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm21541 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm21639 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hr21477 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 8 = false → R.eq 18 9 = false → R.eq 18 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 6 3 4 2 rfl
  have hr21502 : R.eq 19 20 = false → R.eq 19 11 = false → R.eq 19 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 4 6 5 1 0 rfl
  have hr21506 : R.eq 35 27 = false → R.eq 35 16 = false → R.eq 35 0 = false → R.eq 27 16 = false → R.eq 27 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 8 7 6 1 0 rfl
  have hr21562 : R.eq 35 25 = false → R.eq 35 8 = false → R.eq 35 5 = false → R.eq 25 8 = false → R.eq 25 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 8 7 4 2 3 rfl
  have hr21564 : R.eq 35 26 = false → R.eq 35 13 = false → R.eq 35 9 = false → R.eq 26 13 = false → R.eq 26 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 8 7 5 3 4 rfl
  have hr21569 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 12 = false → R.eq 27 20 = false → R.eq 27 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 8 7 6 5 2 rfl
  have hr21601 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 12 = false → R.eq 19 20 = false → R.eq 19 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 7 4 6 5 2 rfl
  have hr21609 : R.eq 35 24 = false → R.eq 35 9 = false → R.eq 35 8 = false → R.eq 24 9 = false → R.eq 24 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 8 7 3 4 2 rfl
  have hr21613 : R.eq 35 24 = false → R.eq 35 9 = false → R.eq 35 7 = false → R.eq 24 9 = false → R.eq 24 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 8 7 3 4 1 rfl
  have hr21614 : R.eq 35 24 = false → R.eq 35 4 = false → R.eq 35 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 8 7 3 1 0 rfl
  have hr21637 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 2 = false → R.eq 27 17 = false → R.eq 27 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 8 7 6 2 1 rfl
  have hr21643 : R.eq 14 19 = false → R.eq 14 16 = false → R.eq 14 0 = false → R.eq 19 16 = false → R.eq 19 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 5 4 6 1 0 rfl
  have hr21689 : R.eq 5 9 = false → R.eq 5 7 = false → R.eq 5 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 2 3 4 1 0 rfl
  have hr21692 : R.eq 25 19 = false → R.eq 25 16 = false → R.eq 25 0 = false → R.eq 19 16 = false → R.eq 19 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 7 4 6 1 0 rfl
  have hr21695 : R.eq 26 14 = false → R.eq 26 19 = false → R.eq 26 16 = false → R.eq 14 19 = false → R.eq 14 16 = false → R.eq 19 16 = false → False := hr4_of hnorain 7 5 4 6 1 rfl
  have hr21702 : R.eq 35 25 = false → R.eq 35 19 = false → R.eq 35 20 = false → R.eq 25 19 = false → R.eq 25 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 8 7 4 6 5 rfl
  have hr21705 : R.eq 33 14 = false → R.eq 33 19 = false → R.eq 33 16 = false → R.eq 14 19 = false → R.eq 14 16 = false → R.eq 19 16 = false → False := hr4_of hnorain 8 5 4 6 1 rfl
  have hr21708 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have hr21714 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 1 = false → R.eq 27 17 = false → R.eq 27 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 8 7 6 2 0 rfl
  have hr21493 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 5 = false → R.eq 27 17 = false → R.eq 27 5 = false → R.eq 17 5 = false → False := hr4_of hnorain 8 7 6 2 3 rfl
  have hr21479 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 5 4 1 0 rfl
  have hr21558 : R.eq 35 25 = false → R.eq 35 8 = false → R.eq 35 2 = false → R.eq 25 8 = false → R.eq 25 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 8 7 4 2 1 rfl
  have hr21497 : R.eq 35 26 = false → R.eq 35 14 = false → R.eq 35 19 = false → R.eq 26 14 = false → R.eq 26 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 8 7 5 4 6 rfl
  have hr21427 : R.eq 14 8 = false → R.eq 14 5 = false → R.eq 14 4 = false → R.eq 8 5 = false → R.eq 8 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 5 4 2 3 1 rfl
  have hr21450 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 5 3 4 2 rfl
  have c21737 : R.eq 8 18 = false → R.eq 8 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm21444; let u1 := hm21517; let u2 := hm21526; hr21477 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21746 : R.eq 0 19 = false → R.eq 0 20 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm21452; let u1 := hm21584; let u2 := hm21713; hr21502 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c21748 : R.eq 0 27 = false → R.eq 0 35 = false → R.eq 16 35 = false → False := fun a0 a1 a2 => let u0 := hm21459; let u1 := hm21476; let u2 := hm21727; hr21506 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21780 : R.eq 5 25 = false → R.eq 5 35 = false → R.eq 8 35 = false → False := fun a0 a1 a2 => let u0 := hm21478; let u1 := hm21568; let u2 := hm21681; hr21562 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21782 : R.eq 9 26 = false → R.eq 9 35 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21512; let u1 := hm21611; let u2 := hm21625; hr21564 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21784 : R.eq 12 27 = false → R.eq 12 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21425; let u1 := hm21566; let u2 := hm21727; hr21569 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21808 : R.eq 12 19 = false → R.eq 12 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm21425; let u1 := hm21553; let u2 := hm21713; hr21601 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u0)
  have c21814 : R.eq 8 24 = false → R.eq 8 35 = false → R.eq 9 35 = false → False := fun a0 a1 a2 => let u0 := hm21463; let u1 := hm21509; let u2 := hm21517; hr21609 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21817 : R.eq 7 24 = false → R.eq 7 35 = false → R.eq 9 35 = false → False := fun a0 a1 a2 => let u0 := hm21463; let u1 := hm21509; let u2 := hm21548; hr21613 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21818 : R.eq 0 24 = false → R.eq 0 35 = false → R.eq 4 35 = false → False := fun a0 a1 a2 => let u0 := hm21509; let u1 := hm21620; let u2 := hm21670; hr21614 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21836 : R.eq 2 27 = false → R.eq 2 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21447; let u1 := hm21559; let u2 := hm21727; hr21637 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21839 : R.eq 0 14 = false → R.eq 0 19 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm21430; let u1 := hm21476; let u2 := hm21556; hr21643 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c21872 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm21494; let u1 := hm21548; let u2 := hm21644; hr21689 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c21875 : R.eq 0 19 = false → R.eq 0 25 = false → R.eq 16 25 = false → False := fun a0 a1 a2 => let u0 := hm21430; let u1 := hm21476; let u2 := hm21553; hr21692 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21878 : R.eq 14 16 = false → R.eq 16 26 = false → R.eq 19 26 = false → False := fun a0 a1 a2 => let u0 := hm21430; let u1 := hm21546; let u2 := hm21556; hr21695 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u0)
  have c21885 : R.eq 19 35 = false → R.eq 20 25 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21553; let u1 := hm21568; let u2 := hm21713; hr21702 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c21887 : R.eq 14 16 = false → R.eq 16 33 = false → R.eq 19 33 = false → False := fun a0 a1 a2 => let u0 := hm21430; let u1 := hm21556; let u2 := hm21675; hr21705 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c21889 : R.eq 0 18 = false → R.eq 0 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm21526; let u1 := hm21620; let u2 := hm21640; hr21708 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21892 : R.eq 1 27 = false → R.eq 1 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21559; let u1 := hm21679; let u2 := hm21727; hr21714 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21907 : R.eq 12 35 = true → R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21444; let u1 := hm21484; let u2 := hm21492; let u3 := hm21494; let u4 := hm21505; let u5 := hm21517; let u6 := hm21522; let u7 := hm21526; let u8 := hm21531; let u9 := hm21532; let u10 := hm21559; let u11 := hm21566; let u12 := hm21568; let u13 := hm21628; let u14 := hm21630; let u15 := hm21644; let u16 := hm21656; let u17 := hm21667; let u18 := hm21672; let u19 := hm21681; let u20 := hm21719; let u21 := hm21727; let u22 := R.transF1 (R.symm 12 35 a0) u16; let u23 := of_f (fun u_h => c21892 u_h u22 a1); let u24 := R.transF1 (R.symm 12 35 a0) u13; let u25 := of_f (fun u_h => c21836 u_h u24 a1); let u26 := R.transF1 (R.symm 12 35 a0) u4; let u27 := R.symm 27 5 (r4_4 hr21493 (R.symmF u21) (R.symmF a1) (R.symmF u26) (R.symmF u10) (R.symmF u14)); let u28 := R.transF1 (R.symm 1 27 u23) (R.symmF u8); let u29 := R.transF1 (R.symm 2 27 u25) u2; let u30 := R.transF1 u27 u29; let u31 := R.transF2 (R.symm 5 27 u27) (R.symmF u11); let u32 := R.transF1 (R.symm 5 27 u27) (R.symmF u3); let u33 := R.transF1 (R.symm 5 27 u27) u18; let u34 := of_f (fun u_h => c21737 u_h u28 u32); let u35 := of_f (fun u_h => c21889 u_h u29 u33); let u36 := R.transF1 (R.symm 8 18 u34) (R.symmF u9); let u37 := R.transF2 (R.symm 0 18 u35) u1; let u38 := R.transF2 (R.symm 0 18 u35) (R.symmF u0); let u39 := of_f (fun u_h => c21872 u30 u38 u_h); let u40 := R.transF2 u39 u31; let u41 := R.transF2 (R.symm 0 18 u35) (R.symmF u36); let u42 := of_f (fun u_h => c21839 u41 u37 u_h); let u43 := R.symm 20 0 (r4_2 hr21479 (R.symmF u6) (R.symmF u40) (R.symmF u17) (R.symmF u41) (R.symmF u15)); let u44 := R.transF2 (R.symm 0 20 u43) a2; let u45 := of_f (fun u_h => c21748 u29 u44 u_h); let u46 := R.trans 14 16 35 u42 u45; let u47 := R.transF1 (R.symm 14 35 u46) u9; let u48 := of_f (fun u_h => c21780 u_h u26 u47); R.transC (R.symm 5 7 u39) u48 u20
  have c21908 : R.eq 17 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21463; let u1 := hm21492; let u2 := hm21494; let u3 := hm21505; let u4 := hm21522; let u5 := hm21531; let u6 := hm21532; let u7 := hm21559; let u8 := hm21566; let u9 := hm21620; let u10 := hm21628; let u11 := hm21630; let u12 := hm21644; let u13 := hm21656; let u14 := hm21667; let u15 := hm21670; let u16 := hm21672; let u17 := hm21713; let u18 := hm21727; let u19 := of_t (fun u_h => c21907 u_h a0 a1); let u20 := of_f (fun u_h => c21784 u_h u19 a1); let u21 := R.transF1 (R.symm 12 27 u20) u13; let u22 := R.transF1 (R.symm 12 27 u20) u10; let u23 := R.transF1 (R.symm 12 27 u20) u3; let u24 := of_f (fun u_h => c21892 u21 u_h a0); let u25 := of_f (fun u_h => c21836 u22 u_h a0); let u26 := R.symm 35 5 (r4_2 hr21493 (R.symmF u18) (R.symmF a0) (R.symmF u7) (R.symmF u23) (R.symmF u11)); let u27 := R.transF1 (R.symm 5 35 u26) (R.symmF u2); let u28 := R.transF1 (R.symm 1 35 u24) (R.symmF u5); let u29 := R.transF1 (R.symm 2 35 u25) u1; let u30 := R.transF1 u26 u29; let u31 := R.transF2 (R.symm 5 35 u26) (R.symmF a1); let u32 := R.transF1 (R.symm 5 35 u26) u16; let u33 := of_f (fun u_h => c21814 u_h u28 u27); let u34 := of_f (fun u_h => c21818 u_h u29 u32); let u35 := R.transF1 (R.symm 8 24 u33) (R.symmF u6); let u36 := R.transF2 (R.symm 0 24 u34) (R.symmF u0); let u37 := R.transF1 (R.symm 0 24 u34) (R.symmF u12); let u38 := R.transF2 (R.symm 0 24 u34) (R.symmF u35); let u39 := of_f (fun u_h => c21872 u30 u36 u_h); let u40 := of_f (fun u_h => c21817 u37 u_h u27); let u41 := R.transF2 u39 u31; let u42 := R.symm 20 0 (r4_2 hr21479 (R.symmF u4) (R.symmF u41) (R.symmF u14) (R.symmF u38) (R.symmF u12)); let u43 := R.transF2 (R.symm 0 20 u42) u8; let u44 := R.transF2 (R.symm 0 20 u42) (R.symmF u17); let u45 := of_f (fun u_h => c21748 u43 u29 u_h); let u46 := of_f (fun u_h => c21839 u38 u44 u_h); let u47 := R.trans 14 16 35 u46 u45; R.transC u40 (R.symm 14 35 u47) u14
  have c21910 : R.eq 0 14 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21437; let u1 := hm21447; let u2 := hm21492; let u3 := hm21522; let u4 := hm21532; let u5 := hm21566; let u6 := hm21568; let u7 := hm21604; let u8 := hm21644; let u9 := hm21667; let u10 := hm21681; let u11 := hm21713; let u12 := hm21719; let u13 := hm21727; let u14 := of_f (fun u_h => c21908 u_h a1); let u15 := R.transF1 (R.symm 17 35 u14) (R.symmF u0); let u16 := of_f (fun u_h => c21885 u15 u_h a1); let u17 := R.transF1 (R.symm 17 35 u14) u1; let u18 := R.transF1 u16 u12; let u19 := R.symm 20 0 (r4_2 hr21479 (R.symmF u3) (R.symmF u18) (R.symmF u9) (R.symmF a0) (R.symmF u8)); let u20 := R.transF2 (R.symm 0 20 u19) a1; let u21 := R.transF2 (R.symm 0 20 u19) u5; let u22 := R.trans 0 20 25 u19 u16; let u23 := R.transF2 (R.symm 0 20 u19) (R.symmF u11); let u24 := of_f (fun u_h => c21748 u21 u20 u_h); let u25 := R.transF1 (R.symm 0 25 u22) (R.symmF u2); let u26 := of_f (fun u_h => c21839 a0 u23 u_h); let u27 := R.symm 35 8 (r4_1 hr21558 (R.symmF u6) (R.symmF u17) (R.symmF u10) (R.symmF u25) (R.symmF u7)); let u28 := R.transF1 (R.symm 8 35 u27) (R.symmF u4); R.transC u26 u24 u28
  have c21911 : R.eq 19 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21433; let u1 := hm21476; let u2 := hm21478; let u3 := hm21494; let u4 := hm21512; let u5 := hm21513; let u6 := hm21517; let u7 := hm21522; let u8 := hm21532; let u9 := hm21546; let u10 := hm21556; let u11 := hm21568; let u12 := hm21584; let u13 := hm21611; let u14 := hm21620; let u15 := hm21625; let u16 := hm21630; let u17 := hm21672; let u18 := hm21681; let u19 := hm21713; let u20 := hm21715; let u21 := of_f (fun u_h => c21908 u_h a1); let u22 := of_f (fun u_h => c21885 a0 u_h a1); let u23 := of_f (fun u_h => c21910 u_h a1); let u24 := R.transF1 (R.symm 17 35 u21) u16; let u25 := R.transF1 (R.symm 20 25 u22) u7; let u26 := R.transF2 (R.symm 0 14 u23) u7; let u27 := R.transF2 (R.symm 0 14 u23) u25; let u28 := R.transF2 (R.symm 0 14 u23) u10; let u29 := R.transF1 (R.symm 0 14 u23) (R.symmF u14); let u30 := R.transF2 u23 u1; let u31 := of_f (fun u_h => c21746 u28 u26 u_h); let u32 := of_f (fun u_h => c21875 u28 u27 u_h); let u33 := R.transF2 u31 u0; let u34 := R.transF2 u31 u20; let u35 := R.symm 35 14 (r4_1 hr21497 (R.symmF u13) (R.symmF a0) (R.symmF u9) (R.symmF u34) u10); let u36 := R.transF1 u32 u18; let u37 := of_f (fun u_h => c21887 u30 u_h u33); let u38 := of_f (fun u_h => c21878 u30 u_h u34); let u39 := R.transF1 u35 u24; let u40 := R.transF1 (R.symm 14 35 u35) u8; let u41 := of_f (fun u_h => c21780 u_h u24 u40); let u42 := R.trans 25 16 33 (R.symm 16 25 u32) u37; let u43 := R.trans 26 16 33 (R.symm 16 26 u38) u37; let u44 := R.transF1 (R.symm 16 26 u38) u36; let u45 := R.symm 8 4 (r4_4 hr21427 (R.symmF u8) (R.symmF u39) (R.symmF u29) (R.symmF u2) (R.symmF u17)); let u46 := R.transF1 (R.symm 5 25 u41) (R.symmF u3); let u47 := R.transF1 (R.symm 25 33 u42) u46; let u48 := R.transF1 u43 u47; let u49 := R.symm 13 8 (r4_4 hr21450 (R.symmF u4) (R.symmF u48) (R.symmF u44) (R.symmF u15) (R.symmF u6)); R.transC u45 u49 u5
  have c21912 : R.eq 20 35 = false → False := fun a0 => let u0 := hm21437; let u1 := of_f (fun u_h => c21908 u_h a0); let u2 := of_f (fun u_h => c21911 u_h a0); R.transC u1 (R.symm 19 35 u2) u0
  exact let u0 := hm21485; let u1 := hm21494; let u2 := hm21505; let u3 := hm21517; let u4 := hm21522; let u5 := hm21541; let u6 := hm21546; let u7 := hm21556; let u8 := hm21568; let u9 := hm21611; let u10 := hm21625; let u11 := hm21639; let u12 := hm21681; let u13 := hm21713; let u14 := of_f (fun u_h => c21912 u_h); let u15 := R.transF2 (R.symm 20 35 u14) (R.symmF u8); let u16 := R.transF1 (R.symm 20 35 u14) u13; let u17 := R.transF1 (R.symm 20 35 u14) u4; let u18 := R.transF1 (R.symm 20 35 u14) u0; let u19 := R.symm 26 19 (r4_4 hr21497 (R.symmF u9) (R.symmF u17) (R.symmF u16) (R.symmF u6) u7); let u20 := R.transF1 (R.symm 19 26 u19) u11; let u21 := R.transF1 u19 u5; let u22 := of_f (fun u_h => c21782 u20 u_h u18); let u23 := of_f (fun u_h => c21808 u21 u_h u15); let u24 := R.transF1 (R.symm 9 35 u22) u1; let u25 := R.transF1 (R.symm 9 35 u22) u3; let u26 := R.transF1 (R.symm 12 25 u23) u2; c21780 u26 u24 u25

theorem bad24_190 : ¬ PathGood 2 4 (codeToTourney 9 528896) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 528896 c
  have hm21461 : R.eq 23 35 = false := R.symmF (hm2_of hnomono 8 7 2 rfl)
  have hm21463 : R.eq 2 23 = false := R.symmF (hm2_of hnomono 7 2 1 rfl)
  have hm21493 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21439 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm21522 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm21532 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm21527 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm21542 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm21615 : R.eq 20 34 = false := R.symmF (hm2_of hnomono 8 6 5 rfl)
  have hm21432 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm21556 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm21567 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm21516 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm21515 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm21634 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21646 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm21571 : R.eq 19 25 = false := R.symmF (hm2_of hnomono 7 4 6 rfl)
  have hm21600 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm21745 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm21421 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm21485 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm21573 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm21459 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm21513 : R.eq 24 35 = false := R.symmF (hm2_of hnomono 8 7 3 rfl)
  have hm21468 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm21709 : R.eq 12 23 = false := R.symmF (hm2_of hnomono 7 2 5 rfl)
  have hm21584 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21668 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21751 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21733 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm21706 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm21441 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm21486 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm21582 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm21761 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21540 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm21509 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm21669 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm21698 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm21525 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm21577 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm21608 : R.eq 17 34 = false := R.symmF (hm2_of hnomono 8 6 2 rfl)
  have hm21677 : R.eq 18 34 = false := R.symmF (hm2_of hnomono 8 6 3 rfl)
  have hm21541 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm21544 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm21623 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm21642 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21692 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm21695 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm21735 : R.eq 1 23 = false := R.symmF (hm2_of hnomono 7 2 0 rfl)
  have hm21659 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm21450 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21483 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm21497 : R.eq 10 26 = false := R.symmF (hm2_of hnomono 7 5 0 rfl)
  have hm21561 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm21565 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm21658 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm21711 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm21747 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hr21471 : R.eq 35 23 = false → R.eq 35 2 = false → R.eq 35 0 = false → R.eq 23 2 = false → R.eq 23 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 8 7 2 1 0 rfl
  have hr21477 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 8 = false → R.eq 18 9 = false → R.eq 18 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 6 3 4 2 rfl
  have hr21530 : R.eq 34 20 = false → R.eq 34 14 = false → R.eq 34 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 8 6 5 4 2 rfl
  have hr21546 : R.eq 19 17 = false → R.eq 19 12 = false → R.eq 19 13 = false → R.eq 17 12 = false → R.eq 17 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 4 6 2 5 3 rfl
  have hr21578 : R.eq 17 12 = false → R.eq 17 13 = false → R.eq 17 4 = false → R.eq 12 13 = false → R.eq 12 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 2 5 3 1 rfl
  have hr21580 : R.eq 35 26 = false → R.eq 35 13 = false → R.eq 35 9 = false → R.eq 26 13 = false → R.eq 26 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 8 7 5 3 4 rfl
  have hr21588 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 11 = false → R.eq 19 20 = false → R.eq 19 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 7 4 6 5 1 rfl
  have hr21611 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr21632 : R.eq 35 24 = false → R.eq 35 9 = false → R.eq 35 8 = false → R.eq 24 9 = false → R.eq 24 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 8 7 3 4 2 rfl
  have hr21638 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 10 = false → R.eq 19 20 = false → R.eq 19 10 = false → R.eq 20 10 = false → False := hr4_of hnorain 7 4 6 5 0 rfl
  have hr21643 : R.eq 23 12 = false → R.eq 23 13 = false → R.eq 23 4 = false → R.eq 12 13 = false → R.eq 12 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 2 5 3 1 rfl
  have hr21649 : R.eq 35 25 = false → R.eq 35 7 = false → R.eq 35 0 = false → R.eq 25 7 = false → R.eq 25 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 8 7 4 1 0 rfl
  have hr21661 : R.eq 17 12 = false → R.eq 17 13 = false → R.eq 17 3 = false → R.eq 12 13 = false → R.eq 12 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 6 2 5 3 0 rfl
  have hr21665 : R.eq 23 12 = false → R.eq 23 13 = false → R.eq 23 9 = false → R.eq 12 13 = false → R.eq 12 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 7 2 5 3 4 rfl
  have hr21673 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 1 = false → R.eq 19 17 = false → R.eq 19 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 5 4 6 2 0 rfl
  have hr21674 : R.eq 19 17 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 6 2 1 0 rfl
  have hr21689 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 13 = false → R.eq 27 20 = false → R.eq 27 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 8 7 6 5 3 rfl
  have hr21723 : R.eq 24 9 = false → R.eq 24 8 = false → R.eq 24 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 3 4 2 0 rfl
  have hr21728 : R.eq 35 25 = false → R.eq 35 19 = false → R.eq 35 20 = false → R.eq 25 19 = false → R.eq 25 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 8 7 4 6 5 rfl
  have hr21740 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 12 = false → R.eq 18 5 = false → R.eq 18 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 7 6 3 2 5 rfl
  have hr21749 : R.eq 35 24 = false → R.eq 35 5 = false → R.eq 35 12 = false → R.eq 24 5 = false → R.eq 24 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 8 7 3 2 5 rfl
  have hr21430 : R.eq 34 17 = false → R.eq 34 12 = false → R.eq 34 13 = false → R.eq 17 12 = false → R.eq 17 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 8 6 2 5 3 rfl
  have hr21478 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 5 4 1 0 rfl
  have hr21433 : R.eq 25 19 = false → R.eq 25 20 = false → R.eq 25 13 = false → R.eq 19 20 = false → R.eq 19 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 7 4 6 5 3 rfl
  have hr21520 : R.eq 35 27 = false → R.eq 35 20 = false → R.eq 35 14 = false → R.eq 27 20 = false → R.eq 27 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 8 7 6 5 4 rfl
  have hr21501 : R.eq 35 26 = false → R.eq 35 14 = false → R.eq 35 19 = false → R.eq 26 14 = false → R.eq 26 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 8 7 5 4 6 rfl
  have hr21448 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 5 3 4 2 rfl
  have hr21536 : R.eq 35 25 = false → R.eq 35 8 = false → R.eq 35 12 = false → R.eq 25 8 = false → R.eq 25 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 8 7 4 2 5 rfl
  have c21770 : R.eq 0 23 = false → R.eq 0 35 = false → R.eq 2 35 = false → False := fun a0 a1 a2 => let u0 := hm21461; let u1 := hm21463; let u2 := hm21493; hr21471 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21771 : R.eq 8 18 = false → R.eq 8 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm21439; let u1 := hm21522; let u2 := hm21532; hr21477 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21791 : R.eq 8 20 = false → R.eq 8 34 = false → R.eq 14 34 = false → False := fun a0 a1 a2 => let u0 := hm21527; let u1 := hm21542; let u2 := hm21615; hr21530 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21799 : R.eq 12 19 = false → R.eq 13 17 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm21432; let u1 := hm21556; let u2 := hm21567; hr21546 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c21820 : R.eq 4 12 = false → R.eq 4 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm21516; let u1 := hm21556; let u2 := hm21567; hr21578 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c21822 : R.eq 9 26 = false → R.eq 9 35 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21515; let u1 := hm21634; let u2 := hm21646; hr21580 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21828 : R.eq 11 19 = false → R.eq 11 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm21571; let u1 := hm21600; let u2 := hm21745; hr21588 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u1)
  have c21846 : R.eq 3 14 = false → R.eq 3 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm21421; let u1 := hm21485; let u2 := hm21573; hr21611 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c21862 : R.eq 8 24 = false → R.eq 8 35 = false → R.eq 9 35 = false → False := fun a0 a1 a2 => let u0 := hm21459; let u1 := hm21513; let u2 := hm21522; hr21632 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21867 : R.eq 10 19 = false → R.eq 10 25 = false → R.eq 20 25 = false → False := fun a0 a1 a2 => let u0 := hm21468; let u1 := hm21571; let u2 := hm21745; hr21638 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u0)
  have c21871 : R.eq 4 12 = false → R.eq 4 23 = false → R.eq 13 23 = false → False := fun a0 a1 a2 => let u0 := hm21516; let u1 := hm21556; let u2 := hm21709; hr21643 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c21876 : R.eq 0 25 = false → R.eq 0 35 = false → R.eq 7 35 = false → False := fun a0 a1 a2 => let u0 := hm21584; let u1 := hm21668; let u2 := hm21751; hr21649 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21884 : R.eq 3 12 = false → R.eq 3 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm21556; let u1 := hm21567; let u2 := hm21733; hr21661 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c21888 : R.eq 9 12 = false → R.eq 9 23 = false → R.eq 13 23 = false → False := fun a0 a1 a2 => let u0 := hm21556; let u1 := hm21646; let u2 := hm21709; hr21665 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c21894 : R.eq 1 14 = false → R.eq 1 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm21432; let u1 := hm21573; let u2 := hm21706; hr21673 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c21895 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm21432; let u1 := hm21441; let u2 := hm21493; hr21674 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21909 : R.eq 13 27 = false → R.eq 13 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21486; let u1 := hm21582; let u2 := hm21761; hr21689 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21934 : R.eq 1 9 = false → R.eq 1 24 = false → R.eq 8 24 = false → False := fun a0 a1 a2 => let u0 := hm21459; let u1 := hm21522; let u2 := hm21540; hr21723 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21939 : R.eq 19 35 = false → R.eq 20 25 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21571; let u1 := hm21584; let u2 := hm21745; hr21728 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c21946 : R.eq 5 27 = false → R.eq 12 18 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm21509; let u1 := hm21532; let u2 := hm21669; hr21740 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c21952 : R.eq 5 35 = false → R.eq 12 24 = false → R.eq 12 35 = false → False := fun a0 a1 a2 => let u0 := hm21509; let u1 := hm21513; let u2 := hm21698; hr21749 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c21965 : R.eq 13 35 = false → R.eq 34 35 = true → False := fun a0 a1 => let u0 := hm21525; let u1 := hm21556; let u2 := hm21567; let u3 := hm21577; let u4 := hm21608; let u5 := hm21615; let u6 := hm21677; let u7 := hm21761; let u8 := R.transF1 a1 a0; let u9 := R.transF1 (R.symm 34 35 a1) u5; let u10 := of_f (fun u_h => c21909 u_h a0 u9); let u11 := R.transF2 (R.symm 13 27 u10) (R.symmF u3); let u12 := R.transF1 (R.symm 13 27 u10) u1; let u13 := R.transF1 (R.symm 13 27 u10) u0; let u14 := R.symm 34 12 (r4_1 hr21430 (R.symmF u4) (R.symmF u8) (R.symmF u2) (R.symmF u11) u1); let u15 := of_f (fun u_h => c21946 u13 u_h u12); R.transC (R.symm 12 18 u15) u14 u6
  have c21966 : R.eq 34 35 = true → False := fun a0 => let u0 := hm21459; let u1 := hm21461; let u2 := hm21486; let u3 := hm21493; let u4 := hm21525; let u5 := hm21527; let u6 := hm21540; let u7 := hm21541; let u8 := hm21542; let u9 := hm21544; let u10 := hm21556; let u11 := hm21571; let u12 := hm21577; let u13 := hm21582; let u14 := hm21584; let u15 := hm21623; let u16 := hm21642; let u17 := hm21646; let u18 := hm21668; let u19 := hm21692; let u20 := hm21695; let u21 := hm21706; let u22 := hm21709; let u23 := hm21735; let u24 := hm21745; let u25 := hm21751; let u26 := hm21761; let u27 := of_f (fun u_h => c21965 u_h a0); let u28 := R.transF1 (R.symm 13 35 u27) (R.symmF u2); let u29 := R.transF2 (R.symm 13 35 u27) (R.symmF u14); let u30 := R.transF1 (R.symm 13 35 u27) u17; let u31 := R.transF2 (R.symm 13 35 u27) (R.symmF u1); let u32 := R.transF1 (R.symm 13 35 u27) u10; let u33 := R.transF1 (R.symm 13 35 u27) u4; let u34 := of_f (fun u_h => c21952 u33 u_h u32); let u35 := R.transF1 (R.symm 12 24 u34) (R.symmF u7); let u36 := R.transF1 u34 u0; let u37 := R.transF1 u34 u20; let u38 := R.transF1 (R.symm 12 24 u34) u9; let u39 := of_f (fun u_h => c21888 u36 u_h u31); let u40 := of_f (fun u_h => c21871 u37 u_h u31); let u41 := of_f (fun u_h => c21862 u38 u_h u30); let u42 := R.transF1 u39 u23; let u43 := R.transF1 (R.symm 4 23 u40) u16; let u44 := R.transF1 (R.symm 8 35 u41) u6; let u45 := R.transF1 (R.symm 8 35 u41) u15; let u46 := R.transF1 (R.symm 8 35 u41) (R.symmF u8); let u47 := of_f (fun u_h => c21934 u42 u_h u38); let u48 := of_f (fun u_h => c21770 u43 u_h u45); let u49 := R.transF1 u27 u44; let u50 := R.transF2 (R.symm 1 24 u47) (R.symmF u35); let u51 := R.transF2 (R.symm 0 35 u48) (R.symmF u28); let u52 := R.transF2 (R.symm 0 35 u48) (R.symmF u46); let u53 := R.symm 20 7 (r4_1 hr21478 (R.symmF u5) (R.symmF u51) (R.symmF u19) (R.symmF u52) (R.symmF u18)); let u54 := R.transF2 u53 u25; let u55 := R.symm 19 13 (r4_4 hr21433 (R.symmF u11) (R.symmF u54) (R.symmF u29) u24 (R.symmF u2)); let u56 := R.transF1 (R.symm 13 19 u55) u49; let u57 := of_f (fun u_h => c21894 u50 u56 u_h); let u58 := R.symm 27 14 (r4_4 hr21520 (R.symmF u26) (R.symmF u28) (R.symmF u46) (R.symmF u13) (R.symmF u5)); R.transC (R.symm 14 17 u57) u58 u12
  have c21967 : R.eq 13 35 = true → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21459; let u1 := hm21461; let u2 := hm21486; let u3 := hm21493; let u4 := hm21525; let u5 := hm21527; let u6 := hm21540; let u7 := hm21541; let u8 := hm21542; let u9 := hm21544; let u10 := hm21556; let u11 := hm21571; let u12 := hm21584; let u13 := hm21608; let u14 := hm21615; let u15 := hm21623; let u16 := hm21642; let u17 := hm21646; let u18 := hm21668; let u19 := hm21692; let u20 := hm21695; let u21 := hm21706; let u22 := hm21709; let u23 := hm21735; let u24 := hm21745; let u25 := hm21751; let u26 := of_t (fun u_h => c21966 u_h); let u27 := R.transF2 (R.symm 13 35 a0) (R.symmF u12); let u28 := R.transF1 (R.symm 13 35 a0) u17; let u29 := R.transF2 (R.symm 13 35 a0) (R.symmF u1); let u30 := R.transF1 (R.symm 13 35 a0) u10; let u31 := R.transF1 (R.symm 13 35 a0) u4; let u32 := of_f (fun u_h => c21952 u31 u_h u30); let u33 := R.transF1 (R.symm 12 24 u32) (R.symmF u7); let u34 := R.transF1 u32 u0; let u35 := R.transF1 u32 u20; let u36 := R.transF1 (R.symm 12 24 u32) u9; let u37 := of_f (fun u_h => c21888 u34 u_h u29); let u38 := of_f (fun u_h => c21871 u35 u_h u29); let u39 := of_f (fun u_h => c21862 u36 u_h u28); let u40 := R.transF1 u37 u23; let u41 := R.transF1 (R.symm 4 23 u38) u16; let u42 := R.transF2 (R.symm 8 35 u39) (R.symmF u26); let u43 := R.transF1 (R.symm 8 35 u39) u6; let u44 := R.transF2 (R.symm 8 35 u39) (R.symmF a1); let u45 := R.transF1 (R.symm 8 35 u39) u15; let u46 := R.transF1 (R.symm 8 35 u39) (R.symmF u8); let u47 := of_f (fun u_h => c21934 u40 u_h u36); let u48 := of_f (fun u_h => c21770 u41 u_h u45); let u49 := of_f (fun u_h => c21791 u44 u42 u_h); let u50 := R.transF1 a0 u43; let u51 := R.transF2 (R.symm 1 24 u47) (R.symmF u33); let u52 := R.transF2 (R.symm 0 35 u48) (R.symmF a1); let u53 := R.transF2 (R.symm 0 35 u48) (R.symmF u46); let u54 := R.symm 20 7 (r4_1 hr21478 (R.symmF u5) (R.symmF u52) (R.symmF u19) (R.symmF u53) (R.symmF u18)); let u55 := R.transF2 u54 u25; let u56 := R.symm 19 13 (r4_4 hr21433 (R.symmF u11) (R.symmF u55) (R.symmF u27) u24 (R.symmF u2)); let u57 := R.transF2 (R.symm 14 34 u49) (R.symmF u13); let u58 := R.transF1 (R.symm 13 19 u56) u50; c21894 u51 u58 u57
  have c21968 : R.eq 13 35 = false → R.eq 20 35 = false → False := fun a0 a1 => let u0 := hm21421; let u1 := hm21432; let u2 := hm21485; let u3 := hm21522; let u4 := hm21525; let u5 := hm21527; let u6 := hm21532; let u7 := hm21541; let u8 := hm21544; let u9 := hm21556; let u10 := hm21567; let u11 := hm21577; let u12 := hm21608; let u13 := hm21623; let u14 := hm21642; let u15 := hm21646; let u16 := hm21659; let u17 := hm21668; let u18 := hm21677; let u19 := hm21692; let u20 := hm21733; let u21 := hm21745; let u22 := hm21751; let u23 := hm21761; let u24 := of_f (fun u_h => c21909 u_h a0 a1); let u25 := R.transF1 (R.symm 13 27 u24) u15; let u26 := R.transF2 (R.symm 13 27 u24) (R.symmF u11); let u27 := R.transF1 (R.symm 13 27 u24) u9; let u28 := R.transF1 (R.symm 13 27 u24) u4; let u29 := of_f (fun u_h => c21946 u28 u_h u27); let u30 := R.transF2 (R.symm 12 18 u29) u18; let u31 := R.transF1 u29 u0; let u32 := R.transF2 (R.symm 12 18 u29) u2; let u33 := R.transF1 (R.symm 12 18 u29) (R.symmF u7); let u34 := R.transF1 u29 u16; let u35 := R.transF1 (R.symm 12 18 u29) u8; let u36 := R.symm 34 13 (r4_2 hr21430 (R.symmF u12) (R.symmF u30) (R.symmF u10) (R.symmF u26) u9); let u37 := of_f (fun u_h => c21884 u31 u_h u26); let u38 := of_f (fun u_h => c21799 u32 u26 u_h); let u39 := of_f (fun u_h => c21820 u34 u_h u26); let u40 := of_f (fun u_h => c21771 u35 u_h u25); let u41 := R.trans 27 13 34 (R.symm 13 27 u24) u36; let u42 := R.transF2 (R.symm 3 17 u37) u1; let u43 := R.transF2 u38 a0; let u44 := R.trans 19 13 34 (R.symm 13 19 u38) u36; let u45 := R.transF1 (R.symm 4 17 u39) u14; let u46 := R.transF1 (R.symm 8 27 u40) u13; let u47 := R.transF1 (R.symm 27 34 u41) u46; let u48 := of_f (fun u_h => c21846 u_h u42 u33); let u49 := of_f (fun u_h => c21939 u43 u_h a1); let u50 := R.transF1 u44 u47; let u51 := of_f (fun u_h => c21895 u45 u_h u50); let u52 := R.transF1 u37 u45; let u53 := R.transF1 (R.symm 3 14 u48) u52; let u54 := R.transF1 u49 u22; let u55 := R.transF2 (R.symm 0 19 u51) u21; hr21478 (R.symmF u5) (R.symmF u54) (R.symmF u55) (R.symmF u19) (R.symmF u53) (R.symmF u17)
  have c21969 : R.eq 20 35 = false → False := fun a0 => let u0 := of_t (fun u_h => c21967 u_h a0); c21968 u0 a0
  exact let u0 := hm21450; let u1 := hm21483; let u2 := hm21486; let u3 := hm21497; let u4 := hm21515; let u5 := hm21522; let u6 := hm21527; let u7 := hm21544; let u8 := hm21561; let u9 := hm21565; let u10 := hm21567; let u11 := hm21571; let u12 := hm21573; let u13 := hm21584; let u14 := hm21600; let u15 := hm21623; let u16 := hm21634; let u17 := hm21646; let u18 := hm21658; let u19 := hm21668; let u20 := hm21711; let u21 := hm21745; let u22 := hm21747; let u23 := hm21751; let u24 := of_f (fun u_h => c21969 u_h); let u25 := R.transF2 (R.symm 20 35 u24) (R.symmF u13); let u26 := R.transF1 (R.symm 20 35 u24) u21; let u27 := R.transF1 (R.symm 20 35 u24) u6; let u28 := R.transF1 (R.symm 20 35 u24) u2; let u29 := R.symm 26 19 (r4_4 hr21501 (R.symmF u16) (R.symmF u27) (R.symmF u26) (R.symmF u8) u12); let u30 := R.transF1 u29 u3; let u31 := R.transF1 u29 u4; let u32 := R.transF1 (R.symm 19 26 u29) u18; let u33 := R.transF1 u29 u22; let u34 := of_f (fun u_h => c21867 u30 u_h u25); let u35 := R.symm 25 13 (r4_2 hr21433 (R.symmF u11) (R.symmF u25) u21 (R.symmF u31) (R.symmF u2)); let u36 := of_f (fun u_h => c21822 u32 u_h u28); let u37 := of_f (fun u_h => c21828 u33 u_h u25); let u38 := R.transF1 (R.symm 10 25 u34) (R.symmF u1); let u39 := R.transF1 u35 u20; let u40 := R.transF1 (R.symm 9 35 u36) u9; let u41 := R.transF1 (R.symm 9 35 u36) u5; let u42 := R.transF1 (R.symm 11 25 u37) u0; let u43 := R.symm 26 8 (r4_2 hr21448 (R.symmF u4) (R.symmF u32) (R.symmF u17) (R.symmF u39) (R.symmF u5)); let u44 := R.symm 35 12 (r4_2 hr21536 (R.symmF u13) (R.symmF u41) (R.symmF u20) (R.symmF u38) u7); let u45 := of_f (fun u_h => c21876 u42 u_h u40); let u46 := R.transF1 (R.symm 8 26 u43) u15; let u47 := R.transF1 (R.symm 12 35 u44) (R.symmF u10); let u48 := R.transF2 (R.symm 0 35 u45) (R.symmF u47); let u49 := R.transF2 (R.symm 0 35 u45) (R.symmF u26); let u50 := R.transF1 u29 u46; c21895 u48 u49 u50

theorem bad24_191 : ¬ PathGood 2 4 (codeToTourney 9 1069568) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 9 1069568 c
  have hm21427 : R.eq 20 26 = false := R.symmF (hm2_of hnomono 7 5 6 rfl)
  have hm21674 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm21693 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm21479 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm21509 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm21535 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm21633 : R.eq 26 35 = false := R.symmF (hm2_of hnomono 8 7 5 rfl)
  have hm21460 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm21519 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm21729 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm21442 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm21534 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm21550 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm21538 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm21594 : R.eq 25 35 = false := R.symmF (hm2_of hnomono 8 7 4 rfl)
  have hm21715 : R.eq 14 25 = false := R.symmF (hm2_of hnomono 7 4 5 rfl)
  have hm21526 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm21527 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm21628 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm21652 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm21524 : R.eq 24 35 = false := R.symmF (hm2_of hnomono 8 7 3 rfl)
  have hm21643 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm21695 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm21638 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm21728 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm21574 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm21589 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm21759 : R.eq 27 35 = false := R.symmF (hm2_of hnomono 8 7 6 rfl)
  have hm21565 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm21713 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm21663 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm21498 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm21425 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm21543 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm21582 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm21596 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm21733 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm21747 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm21575 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm21569 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm21673 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm21754 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm21469 : R.eq 9 24 = false := R.symmF (hm2_of hnomono 7 3 4 rfl)
  have hm21700 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm21750 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hr21463 : R.eq 26 20 = false → R.eq 26 18 = false → R.eq 26 5 = false → R.eq 20 18 = false → R.eq 20 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 7 5 6 3 2 rfl
  have hr21494 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 5 3 2 1 rfl
  have hr21516 : R.eq 35 26 = false → R.eq 35 20 = false → R.eq 35 18 = false → R.eq 26 20 = false → R.eq 26 18 = false → R.eq 20 18 = false → False := hr4_of hnorain 8 7 5 6 3 rfl
  have hr21557 : R.eq 5 12 = false → R.eq 5 11 = false → R.eq 5 0 = false → R.eq 12 11 = false → R.eq 12 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 3 2 5 1 0 rfl
  have hr21573 : R.eq 20 18 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 6 3 2 1 rfl
  have hr21593 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr21601 : R.eq 35 25 = false → R.eq 35 14 = false → R.eq 35 20 = false → R.eq 25 14 = false → R.eq 25 20 = false → R.eq 14 20 = false → False := hr4_of hnorain 8 7 4 5 6 rfl
  have hr21610 : R.eq 35 26 = false → R.eq 35 13 = false → R.eq 35 4 = false → R.eq 26 13 = false → R.eq 26 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 8 7 5 3 1 rfl
  have hr21611 : R.eq 35 26 = false → R.eq 35 13 = false → R.eq 35 5 = false → R.eq 26 13 = false → R.eq 26 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 8 7 5 3 2 rfl
  have hr21622 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 5 3 4 2 1 rfl
  have hr21637 : R.eq 35 24 = false → R.eq 35 4 = false → R.eq 35 0 = false → R.eq 24 4 = false → R.eq 24 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 8 7 3 1 0 rfl
  have hr21639 : R.eq 9 14 = false → R.eq 9 11 = false → R.eq 9 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 3 4 5 1 0 rfl
  have hr21641 : R.eq 35 27 = false → R.eq 35 17 = false → R.eq 35 12 = false → R.eq 27 17 = false → R.eq 27 12 = false → R.eq 17 12 = false → False := hr4_of hnorain 8 7 6 2 5 rfl
  have hr21647 : R.eq 25 8 = false → R.eq 25 12 = false → R.eq 25 13 = false → R.eq 8 12 = false → R.eq 8 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 7 4 2 5 3 rfl
  have hr21659 : R.eq 20 18 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 6 3 1 0 rfl
  have hr21684 : R.eq 26 13 = false → R.eq 26 4 = false → R.eq 26 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 5 3 1 0 rfl
  have hr21685 : R.eq 9 8 = false → R.eq 9 2 = false → R.eq 9 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 3 4 2 1 0 rfl
  have hr21686 : R.eq 13 5 = false → R.eq 13 2 = false → R.eq 13 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 3 2 1 0 rfl
  have hr21708 : R.eq 26 13 = false → R.eq 26 5 = false → R.eq 26 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 5 3 2 1 rfl
  have hr21562 : R.eq 35 27 = false → R.eq 35 19 = false → R.eq 35 14 = false → R.eq 27 19 = false → R.eq 27 14 = false → R.eq 19 14 = false → False := hr4_of hnorain 8 7 6 4 5 rfl
  have hr21484 : R.eq 25 14 = false → R.eq 25 20 = false → R.eq 25 18 = false → R.eq 14 20 = false → R.eq 14 18 = false → R.eq 20 18 = false → False := hr4_of hnorain 7 4 5 6 3 rfl
  have hr21426 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 6 4 5 3 2 rfl
  have hr21434 : R.eq 25 14 = false → R.eq 25 13 = false → R.eq 25 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 4 5 3 2 rfl
  have hr21563 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 3 4 1 0 rfl
  have hr21449 : R.eq 35 24 = false → R.eq 35 5 = false → R.eq 35 2 = false → R.eq 24 5 = false → R.eq 24 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 8 7 3 2 1 rfl
  have c21767 : R.eq 5 20 = false → R.eq 5 26 = false → R.eq 18 26 = false → False := fun a0 a1 a2 => let u0 := hm21427; let u1 := hm21674; let u2 := hm21693; hr21463 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21779 : R.eq 2 13 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm21479; let u1 := hm21509; let u2 := hm21535; hr21494 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21790 : R.eq 18 26 = false → R.eq 18 35 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21427; let u1 := hm21633; let u2 := hm21693; hr21516 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c21810 : R.eq 0 5 = false → R.eq 0 12 = false → R.eq 5 11 = false → False := fun a0 a1 a2 => let u0 := hm21460; let u1 := hm21519; let u2 := hm21729; hr21557 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c21819 : R.eq 2 18 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm21479; let u1 := hm21674; let u2 := hm21693; hr21573 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21833 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm21442; let u1 := hm21534; let u2 := hm21550; hr21593 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c21839 : R.eq 14 35 = false → R.eq 20 25 = false → R.eq 20 35 = false → False := fun a0 a1 a2 => let u0 := hm21538; let u1 := hm21594; let u2 := hm21715; hr21601 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c21846 : R.eq 4 26 = false → R.eq 4 35 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21526; let u1 := hm21527; let u2 := hm21633; hr21610 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21847 : R.eq 5 26 = false → R.eq 5 35 = false → R.eq 13 35 = false → False := fun a0 a1 a2 => let u0 := hm21526; let u1 := hm21535; let u2 := hm21633; hr21611 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21854 : R.eq 2 9 = false → R.eq 2 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm21534; let u1 := hm21628; let u2 := hm21652; hr21622 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21866 : R.eq 0 24 = false → R.eq 0 35 = false → R.eq 4 35 = false → False := fun a0 a1 a2 => let u0 := hm21524; let u1 := hm21643; let u2 := hm21695; hr21637 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c21867 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm21460; let u1 := hm21638; let u2 := hm21728; hr21639 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c21869 : R.eq 12 27 = false → R.eq 12 35 = false → R.eq 17 35 = false → False := fun a0 a1 a2 => let u0 := hm21574; let u1 := hm21589; let u2 := hm21759; hr21641 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21874 : R.eq 8 13 = false → R.eq 12 25 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm21550; let u1 := hm21565; let u2 := hm21713; hr21647 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c21882 : R.eq 0 18 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm21643; let u1 := hm21663; let u2 := hm21693; hr21659 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c21902 : R.eq 0 13 = false → R.eq 0 26 = false → R.eq 4 26 = false → False := fun a0 a1 a2 => let u0 := hm21526; let u1 := hm21527; let u2 := hm21643; hr21684 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c21903 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm21498; let u1 := hm21534; let u2 := hm21628; hr21685 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21904 : R.eq 0 5 = false → R.eq 0 13 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm21479; let u1 := hm21498; let u2 := hm21535; hr21686 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c21923 : R.eq 2 13 = false → R.eq 2 26 = false → R.eq 5 26 = false → False := fun a0 a1 a2 => let u0 := hm21479; let u1 := hm21526; let u2 := hm21535; hr21708 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c21960 : R.eq 20 35 = true → False := fun a0 => let u0 := hm21425; let u1 := hm21538; let u2 := hm21543; let u3 := hm21582; let u4 := hm21594; let u5 := hm21596; let u6 := hm21638; let u7 := hm21693; let u8 := hm21713; let u9 := hm21715; let u10 := hm21733; let u11 := hm21747; let u12 := hm21759; let u13 := R.transF2 (R.symm 20 35 a0) (R.symmF u4); let u14 := R.transF1 (R.symm 20 35 a0) u11; let u15 := R.transF1 (R.symm 20 35 a0) u1; let u16 := R.transF1 (R.symm 20 35 a0) u10; let u17 := R.transF1 (R.symm 20 35 a0) u0; let u18 := R.symm 27 14 (r4_4 hr21562 (R.symmF u12) (R.symmF u14) (R.symmF u15) (R.symmF u5) (R.symmF u3)); let u19 := of_f (fun u_h => c21869 u_h u17 u16); let u20 := R.transF2 (R.symm 14 27 u18) (R.symmF u2); let u21 := R.transF1 (R.symm 14 27 u18) u6; let u22 := R.transF2 (R.symm 12 27 u19) (R.symmF u2); let u23 := R.transF1 u19 u21; let u24 := R.symm 25 18 (r4_2 hr21484 (R.symmF u9) (R.symmF u13) u1 u20 (R.symmF u7)); let u25 := of_f (fun u_h => c21833 u_h u23 u22); R.transC u25 u24 u8
  have c21961 : R.eq 0 13 = true → R.eq 18 26 = true → False := fun a0 a1 => let u0 := hm21479; let u1 := hm21498; let u2 := hm21509; let u3 := hm21535; let u4 := hm21565; let u5 := hm21575; let u6 := hm21582; let u7 := hm21628; let u8 := hm21633; let u9 := hm21652; let u10 := hm21674; let u11 := hm21713; let u12 := hm21715; let u13 := hm21728; let u14 := hm21729; let u15 := hm21747; let u16 := of_t (fun u_h => c21960 u_h); let u17 := R.transF2 (R.symm 0 13 a0) (R.symmF u4); let u18 := R.transF2 (R.symm 0 13 a0) (R.symmF u3); let u19 := R.transF1 (R.symm 18 26 a1) u10; let u20 := of_f (fun u_h => c21810 u18 u17 u_h); let u21 := R.transF2 (R.symm 5 11 u20) u13; let u22 := R.transF2 (R.symm 0 13 a0) u2; let u23 := R.transF2 (R.symm 0 13 a0) (R.symmF u9); let u24 := R.transF1 (R.symm 0 13 a0) (R.symmF u1); let u25 := R.transF1 (R.symm 5 11 u20) u0; let u26 := of_f (fun u_h => c21867 u23 u22 u_h); let u27 := of_f (fun u_h => c21923 u24 u_h u19); let u28 := R.transF2 (R.symm 2 26 u27) u8; let u29 := of_f (fun u_h => c21779 u24 u_h u21); let u30 := R.transF1 u26 u25; let u31 := of_f (fun u_h => c21854 u30 u24 u_h); let u32 := R.transF2 u31 u5; let u33 := R.symm 19 5 (r4_2 hr21426 (R.symmF u6) (R.symmF u32) (R.symmF u2) (R.symmF u21) (R.symmF u3)); let u34 := R.transF2 (R.symm 5 19 u33) u15; let u35 := R.transF2 u29 u28; let u36 := R.transF2 u31 u11; let u37 := R.symm 25 5 (r4_2 hr21434 (R.symmF u12) (R.symmF u36) (R.symmF u2) (R.symmF u21) (R.symmF u3)); let u38 := of_f (fun u_h => c21839 u35 u_h u16); R.transC u37 (R.symm 20 25 u38) u34
  have c21962 : R.eq 18 26 = true → False := fun a0 => let u0 := hm21442; let u1 := hm21509; let u2 := hm21519; let u3 := hm21535; let u4 := hm21550; let u5 := hm21569; let u6 := hm21628; let u7 := hm21652; let u8 := hm21663; let u9 := hm21673; let u10 := hm21674; let u11 := hm21713; let u12 := hm21715; let u13 := hm21728; let u14 := hm21729; let u15 := hm21754; let u16 := of_t (fun u_h => c21961 u_h a0); let u17 := R.transF1 (R.symm 18 26 a0) u0; let u18 := R.transF1 (R.symm 18 26 a0) u10; let u19 := R.transF1 (R.symm 18 26 a0) u8; let u20 := of_f (fun u_h => c21902 u16 u_h u19); let u21 := R.transF2 (R.symm 0 26 u20) (R.symmF u17); let u22 := R.transF2 (R.symm 0 26 u20) (R.symmF u18); let u23 := of_f (fun u_h => c21904 u22 u16 u_h); let u24 := R.transF2 (R.symm 2 13 u23) (R.symmF u7); let u25 := of_f (fun u_h => c21903 u_h u21 u24); let u26 := R.transF2 (R.symm 0 8 u25) u4; let u27 := of_f (fun u_h => c21810 u22 u26 u_h); let u28 := R.symm 13 7 (r4_1 hr21563 (R.symmF u7) (R.symmF u16) (R.symmF u5) (R.symmF u21) (R.symmF u9)); let u29 := R.transF1 (R.symm 2 13 u23) (R.symmF u6); let u30 := R.transF2 (R.symm 5 11 u27) u13; let u31 := R.transF2 u28 u15; let u32 := of_f (fun u_h => c21874 u29 u_h u31); let u33 := R.symm 25 5 (r4_2 hr21434 (R.symmF u12) (R.symmF u31) (R.symmF u1) (R.symmF u30) (R.symmF u3)); R.transC u33 (R.symm 12 25 u32) u2
  have c21973 : R.eq 0 26 = true → False := fun a0 => let u0 := hm21427; let u1 := hm21469; let u2 := hm21509; let u3 := hm21519; let u4 := hm21526; let u5 := hm21535; let u6 := hm21538; let u7 := hm21550; let u8 := hm21575; let u9 := hm21582; let u10 := hm21594; let u11 := hm21633; let u12 := hm21643; let u13 := hm21652; let u14 := hm21663; let u15 := hm21674; let u16 := hm21693; let u17 := hm21695; let u18 := hm21700; let u19 := hm21713; let u20 := hm21715; let u21 := hm21729; let u22 := hm21747; let u23 := hm21750; let u24 := of_t (fun u_h => c21960 u_h); let u25 := of_t (fun u_h => c21962 u_h); let u26 := of_f (fun u_h => c21790 u25 u_h u24); let u27 := R.transF1 (R.symm 18 35 u26) u14; let u28 := R.transF2 (R.symm 0 26 a0) u11; let u29 := R.transF2 (R.symm 0 26 a0) (R.symmF u0); let u30 := R.transF2 (R.symm 0 26 a0) (R.symmF u25); let u31 := of_f (fun u_h => c21882 u30 u29 u_h); let u32 := R.transF2 (R.symm 4 20 u31) u0; let u33 := R.transF2 (R.symm 0 26 a0) (R.symmF u4); let u34 := of_f (fun u_h => c21866 u_h u28 u27); let u35 := of_f (fun u_h => c21846 u32 u27 u_h); let u36 := R.transF2 (R.symm 13 35 u35) (R.symmF u10); let u37 := R.transF2 (R.symm 0 24 u34) (R.symmF u1); let u38 := R.transF2 (R.symm 0 24 u34) (R.symmF u18); let u39 := of_f (fun u_h => c21904 u38 u33 u_h); let u40 := R.transF2 (R.symm 2 13 u39) (R.symmF u13); let u41 := of_f (fun u_h => c21903 u_h u37 u40); let u42 := R.transF2 (R.symm 0 8 u41) u7; let u43 := of_f (fun u_h => c21810 u38 u42 u_h); let u44 := R.transF2 (R.symm 5 11 u43) u23; let u45 := of_f (fun u_h => c21767 u_h u44 u25); let u46 := R.transF2 (R.symm 5 20 u45) (R.symmF u22); let u47 := R.transF2 (R.symm 5 20 u45) (R.symmF u6); let u48 := R.symm 19 13 (r4_1 hr21426 (R.symmF u9) (R.symmF u46) (R.symmF u2) (R.symmF u47) (R.symmF u5)); let u49 := R.symm 25 5 (r4_2 hr21434 (R.symmF u20) (R.symmF u36) (R.symmF u2) (R.symmF u47) (R.symmF u5)); let u50 := R.transF1 u48 u8; let u51 := R.transF1 (R.symm 5 25 u49) (R.symmF u3); c21874 u50 u51 u36
  have c21974 : R.eq 0 13 = true → R.eq 2 26 = false → False := fun a0 _ => let u0 := hm21509; let u1 := hm21519; let u2 := hm21535; let u3 := hm21538; let u4 := hm21565; let u5 := hm21575; let u6 := hm21582; let u7 := hm21594; let u8 := hm21633; let u9 := hm21674; let u10 := hm21693; let u11 := hm21713; let u12 := hm21715; let u13 := hm21729; let u14 := hm21747; let u15 := hm21750; let u16 := of_t (fun u_h => c21960 u_h); let u17 := of_t (fun u_h => c21962 u_h); let u18 := of_f (fun u_h => c21790 u17 u_h u16); let u19 := R.transF1 (R.symm 18 35 u18) u9; let u20 := R.transF2 (R.symm 0 13 a0) (R.symmF u4); let u21 := R.transF2 (R.symm 0 13 a0) (R.symmF u2); let u22 := of_f (fun u_h => c21810 u21 u20 u_h); let u23 := R.transF2 (R.symm 5 11 u22) u15; let u24 := of_f (fun u_h => c21847 u23 u19 u_h); let u25 := of_f (fun u_h => c21767 u_h u23 u17); let u26 := R.transF2 (R.symm 13 35 u24) (R.symmF u7); let u27 := R.transF2 (R.symm 5 20 u25) (R.symmF u14); let u28 := R.transF2 (R.symm 5 20 u25) (R.symmF u3); let u29 := R.symm 19 13 (r4_1 hr21426 (R.symmF u6) (R.symmF u27) (R.symmF u0) (R.symmF u28) (R.symmF u2)); let u30 := R.symm 25 5 (r4_2 hr21434 (R.symmF u12) (R.symmF u26) (R.symmF u0) (R.symmF u28) (R.symmF u2)); let u31 := R.transF1 u29 u5; let u32 := R.transF1 (R.symm 5 25 u30) (R.symmF u1); c21874 u31 u32 u26
  have c21975 : R.eq 5 26 = true → R.eq 0 13 = false → False := fun a0 a1 => let u0 := hm21425; let u1 := hm21427; let u2 := hm21442; let u3 := hm21550; let u4 := hm21652; let u5 := hm21663; let u6 := hm21693; let u7 := hm21729; let u8 := hm21750; let u9 := of_t (fun u_h => c21973 u_h); let u10 := R.transF1 a0 u9; let u11 := R.transF2 (R.symm 5 26 a0) (R.symmF u8); let u12 := of_f (fun u_h => c21902 a1 u9 u_h); let u13 := of_f (fun u_h => c21904 u10 a1 u_h); let u14 := of_f (fun u_h => c21810 u10 u_h u11); let u15 := R.transF2 (R.symm 4 26 u12) (R.symmF u1); let u16 := R.transF2 (R.symm 2 13 u13) (R.symmF u4); let u17 := R.transF2 (R.symm 0 12 u14) u0; let u18 := R.transF2 (R.symm 0 12 u14) (R.symmF u3); let u19 := of_f (fun u_h => c21882 u_h u17 u15); let u20 := of_f (fun u_h => c21903 u18 u_h u16); R.transC (R.symm 0 9 u20) u19 u2
  have c21976 : R.eq 2 26 = false → False := fun a0 => let u0 := hm21509; let u1 := hm21519; let u2 := hm21535; let u3 := hm21538; let u4 := hm21575; let u5 := hm21582; let u6 := hm21594; let u7 := hm21633; let u8 := hm21674; let u9 := hm21693; let u10 := hm21713; let u11 := hm21715; let u12 := hm21747; let u13 := of_t (fun u_h => c21960 u_h); let u14 := of_t (fun u_h => c21962 u_h); let u15 := of_f (fun u_h => c21790 u14 u_h u13); let u16 := R.transF1 (R.symm 18 35 u15) u8; let u17 := of_t (fun u_h => c21974 u_h a0); let u18 := of_t (fun u_h => c21975 u_h u17); let u19 := of_f (fun u_h => c21847 u18 u16 u_h); let u20 := of_f (fun u_h => c21767 u_h u18 u14); let u21 := R.transF2 (R.symm 5 20 u20) (R.symmF u12); let u22 := R.transF2 (R.symm 5 20 u20) (R.symmF u3); let u23 := R.symm 19 13 (r4_1 hr21426 (R.symmF u5) (R.symmF u21) (R.symmF u0) (R.symmF u22) (R.symmF u2)); let u24 := R.transF1 u23 u4; let u25 := R.transF2 (R.symm 13 35 u19) (R.symmF u6); let u26 := R.symm 25 5 (r4_2 hr21434 (R.symmF u11) (R.symmF u25) (R.symmF u0) (R.symmF u22) (R.symmF u2)); let u27 := of_f (fun u_h => c21874 u24 u_h u25); R.transC u26 (R.symm 12 25 u27) u1
  exact let u0 := hm21427; let u1 := hm21469; let u2 := hm21479; let u3 := hm21509; let u4 := hm21524; let u5 := hm21526; let u6 := hm21535; let u7 := hm21538; let u8 := hm21575; let u9 := hm21582; let u10 := hm21628; let u11 := hm21633; let u12 := hm21652; let u13 := hm21674; let u14 := hm21693; let u15 := hm21700; let u16 := hm21747; let u17 := of_t (fun u_h => c21960 u_h); let u18 := of_t (fun u_h => c21962 u_h); let u19 := of_f (fun u_h => c21790 u18 u_h u17); let u20 := R.transF1 (R.symm 18 35 u19) u13; let u21 := of_f (fun u_h => c21976 u_h); let u22 := R.transF2 (R.symm 2 26 u21) u11; let u23 := R.transF2 (R.symm 2 26 u21) (R.symmF u0); let u24 := R.transF2 (R.symm 2 26 u21) (R.symmF u18); let u25 := R.transF2 (R.symm 2 26 u21) (R.symmF u5); let u26 := R.symm 24 2 (r4_4 hr21449 (R.symmF u4) (R.symmF u20) (R.symmF u22) (R.symmF u15) (R.symmF u2)); let u27 := of_f (fun u_h => c21819 u24 u23 u_h); let u28 := R.transF2 (R.symm 2 24 u26) (R.symmF u1); let u29 := R.transF2 (R.symm 5 20 u27) (R.symmF u16); let u30 := R.transF2 (R.symm 5 20 u27) (R.symmF u7); let u31 := of_f (fun u_h => c21854 u28 u25 u_h); let u32 := R.symm 19 13 (r4_1 hr21426 (R.symmF u9) (R.symmF u29) (R.symmF u3) (R.symmF u30) (R.symmF u6)); R.transC u31 u32 u8

end TournamentEdgeColor.MaxLean
