/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.MaxLeanCore

@[expose] public section
namespace TournamentEdgeColor.MaxLean

theorem bad24_48 : ¬ PathGood 2 4 (codeToTourney 7 266257) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 266257 c
  have hm4009 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4106 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4141 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4036 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4082 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4098 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4023 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4101 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm4129 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4052 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4075 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4015 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4059 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4037 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4119 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4124 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4014 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4017 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4061 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4087 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4031 : R.eq 4 18 = false := hm2_of hnomono 1 3 6 rfl
  have hm4114 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4135 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4034 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4127 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4011 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4072 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4070 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm3997 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4086 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4118 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4140 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4103 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hr4050 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr4062 : R.eq 8 12 = false → R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 13 = false → R.eq 12 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 2 5 3 6 rfl
  have hr4063 : R.eq 9 18 = false → R.eq 9 17 = false → R.eq 9 2 = false → R.eq 18 17 = false → R.eq 18 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 4 3 6 2 1 rfl
  have hr4065 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 4 3 2 1 rfl
  have hr4067 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4125 : R.eq 18 19 = false → R.eq 18 8 = false → R.eq 18 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 3 6 4 2 1 rfl
  have hr4131 : R.eq 9 18 = false → R.eq 9 17 = false → R.eq 9 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 4 3 6 2 0 rfl
  have hr4138 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 3 6 4 1 rfl
  have hr4144 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr4153 : R.eq 4 18 = false → R.eq 4 20 = false → R.eq 4 14 = false → R.eq 18 20 = false → R.eq 18 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 1 3 6 5 4 rfl
  have hr4155 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 12 = false → R.eq 9 5 = false → R.eq 9 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 6 4 3 2 5 rfl
  have hr4156 : R.eq 19 8 = false → R.eq 19 12 = false → R.eq 19 13 = false → R.eq 8 12 = false → R.eq 8 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 6 4 2 5 3 rfl
  have hr4158 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 4 = false → R.eq 14 7 = false → R.eq 14 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 6 5 4 1 3 rfl
  have hr4032 : R.eq 12 14 = false → R.eq 12 9 = false → R.eq 12 18 = false → R.eq 14 9 = false → R.eq 14 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 2 5 4 3 6 rfl
  have hr4000 : R.eq 2 4 = false → R.eq 2 18 = false → R.eq 2 19 = false → R.eq 4 18 = false → R.eq 4 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 2 1 3 6 4 rfl
  have hr4002 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have c4176 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4106; let u2 := hm4141; hr4050 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4183 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4082; let u2 := hm4098; hr4062 u0 a0 a1 u1 a2 u2
  have c4184 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4101; let u2 := hm4129; hr4063 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4185 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4052; let u1 := hm4075; let u2 := hm4106; hr4065 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4186 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4015; let u2 := hm4059; hr4067 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4221 : R.eq 2 18 = false → R.eq 2 19 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4037; let u1 := hm4119; let u2 := hm4124; hr4125 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4225 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4101; let u2 := hm4129; hr4131 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4230 : R.eq 7 13 = false → R.eq 7 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4098; let u2 := hm4124; hr4138 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c4234 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4052; let u1 := hm4061; let u2 := hm4087; hr4144 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4242 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4015; let u2 := hm4031; hr4153 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c4244 : R.eq 5 19 = false → R.eq 9 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4075; let u1 := hm4114; let u2 := hm4135; hr4155 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4245 : R.eq 8 13 = false → R.eq 12 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4082; let u2 := hm4119; hr4156 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c4247 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4034; let u2 := hm4127; hr4158 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4253 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4011; let u1 := hm4031; let u2 := hm4059; let u3 := hm4072; let u4 := hm4098; let u5 := hm4106; let u6 := hm4127; let u7 := hm4141; let u8 := R.transF1 a0 u1; let u9 := R.transF1 (R.symm 14 18 a0) u6; let u10 := R.transF1 (R.symm 14 18 a0) u2; let u11 := R.transF1 a1 u7; let u12 := of_f (fun u_h => c4230 u_h u9 u11); let u13 := R.transF2 (R.symm 7 13 u12) u7; let u14 := of_f (fun u_h => c4247 u8 u_h u13); let u15 := R.transF1 (R.symm 4 20 u14) u0; let u16 := R.transF1 (R.symm 4 20 u14) (R.symmF u3); let u17 := of_f (fun u_h => c4176 u_h u15 u16); let u18 := R.transF2 (R.symm 2 13 u17) u4; let u19 := R.transF2 (R.symm 2 13 u17) u11; c4221 u18 u19 u10
  have c4254 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4036; let u1 := hm4052; let u2 := hm4070; let u3 := hm4098; let u4 := hm4114; let u5 := hm4119; let u6 := hm4129; let u7 := hm4141; let u8 := of_t (fun u_h => c4253 u_h a0); let u9 := R.transF1 a0 u7; let u10 := R.transF1 (R.symm 19 20 a0) u5; let u11 := of_f (fun u_h => c4186 u_h u10 u8); let u12 := R.transF2 (R.symm 8 18 u11) (R.symmF u3); let u13 := R.transF1 (R.symm 8 18 u11) (R.symmF u0); let u14 := of_f (fun u_h => c4245 u12 u_h u9); let u15 := R.symm 12 9 (r4_1 hr4032 u2 u13 (R.symmF u1) u8 u6); R.transC u15 u14 u4
  have c4255 : R.eq 4 20 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4011; let u1 := hm4031; let u2 := hm4072; let u3 := hm4098; let u4 := hm4106; let u5 := hm4124; let u6 := hm4141; let u7 := of_t (fun u_h => c4254 u_h); let u8 := R.transF1 (R.symm 4 20 a0) u0; let u9 := R.transF1 (R.symm 4 20 a0) (R.symmF u2); let u10 := of_f (fun u_h => c4176 u_h u8 u9); let u11 := R.transF2 (R.symm 2 13 u10) u3; let u12 := R.transF2 (R.symm 2 13 u10) a1; let u13 := R.transF2 (R.symm 4 20 a0) (R.symmF u7); hr4000 u0 u11 u12 u1 u13 u5
  have c4256 : R.eq 4 14 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4011; let u2 := hm4023; let u3 := hm4052; let u4 := hm4072; let u5 := hm4075; let u6 := hm4086; let u7 := hm4106; let u8 := hm4118; let u9 := hm4140; let u10 := R.transF1 (R.symm 4 14 a0) u8; let u11 := R.transF1 (R.symm 4 14 a0) u0; let u12 := R.transF1 (R.symm 4 14 a0) u1; let u13 := R.transF1 (R.symm 4 14 a0) (R.symmF u4); let u14 := of_f (fun u_h => c4234 u_h u10 u11); let u15 := of_f (fun u_h => c4185 u_h u12 u13); let u16 := R.transF1 (R.symm 0 9 u14) (R.symmF u6); let u17 := R.transF2 u15 u2; let u18 := R.symm 14 1 (r4_2 hr4002 (R.symmF u3) (R.symmF u13) (R.symmF u5) (R.symmF u16) (R.symmF u9)); let u19 := of_f (fun u_h => c4225 u16 u_h u17); R.transC (R.symm 1 14 u18) u19 a1
  have c4257 : R.eq 4 20 = true → False := fun a0 => let u0 := hm4009; let u1 := hm4011; let u2 := hm4072; let u3 := hm4082; let u4 := hm4098; let u5 := hm4101; let u6 := hm4103; let u7 := hm4106; let u8 := hm4114; let u9 := hm4129; let u10 := hm4141; let u11 := of_f (fun u_h => c4255 a0 u_h); let u12 := R.transF1 (R.symm 4 20 a0) u1; let u13 := R.transF1 (R.symm 4 20 a0) (R.symmF u2); let u14 := R.transF1 u11 u8; let u15 := R.transF1 (R.symm 13 19 u11) u3; let u16 := R.transF1 (R.symm 13 19 u11) u0; let u17 := of_f (fun u_h => c4176 u_h u12 u13); let u18 := of_f (fun u_h => c4244 u16 u_h u15); let u19 := R.transF2 (R.symm 2 13 u17) u4; let u20 := R.transF2 (R.symm 2 13 u17) (R.symmF u14); let u21 := R.transF2 (R.symm 9 12 u18) u6; c4184 u20 u19 u21
  have c4258 : R.eq 14 18 = false → False := fun a0 => let u0 := of_t (fun u_h => c4257 u_h); let u1 := of_t (fun u_h => c4256 u_h a0); c4242 u1 u0 a0
  exact let u0 := hm4031; let u1 := hm4059; let u2 := hm4070; let u3 := hm4082; let u4 := hm4098; let u5 := hm4119; let u6 := hm4127; let u7 := hm4141; let u8 := of_t (fun u_h => c4257 u_h); let u9 := of_f (fun u_h => c4258 u_h); let u10 := R.transF1 u9 u0; let u11 := R.transF1 (R.symm 14 18 u9) u6; let u12 := R.transF1 (R.symm 14 18 u9) u2; let u13 := R.transF1 (R.symm 14 18 u9) u1; let u14 := of_f (fun u_h => c4247 u10 u8 u_h); let u15 := of_f (fun u_h => c4183 u_h u13 u12); let u16 := R.transF2 (R.symm 7 20 u14) (R.symmF u7); let u17 := R.transF2 u15 u5; c4230 u16 u11 u17

theorem bad24_49 : ¬ PathGood 2 4 (codeToTourney 7 266258) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 266258 c
  have hm4016 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4037 : R.eq 4 18 = false := hm2_of hnomono 1 3 6 rfl
  have hm4128 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4040 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4095 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4111 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4001 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4019 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4064 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4052 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4097 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4116 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4139 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm4022 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4140 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4041 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4083 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4129 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4152 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4133 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4115 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4008 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4033 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4039 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4078 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4143 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4158 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4057 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4145 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4015 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4063 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4066 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4096 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4134 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4161 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hr4031 : R.eq 1 2 = false → R.eq 1 4 = false → R.eq 1 18 = false → R.eq 2 4 = false → R.eq 2 18 = false → R.eq 4 18 = false → False := hr4_of hnorain 0 2 1 3 6 rfl
  have hr4067 : R.eq 8 12 = false → R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 13 = false → R.eq 12 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 2 5 3 6 rfl
  have hr4076 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4084 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 5 1 0 2 rfl
  have hr4106 : R.eq 1 12 = false → R.eq 1 13 = false → R.eq 1 18 = false → R.eq 12 13 = false → R.eq 12 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 0 2 5 3 6 rfl
  have hr4155 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 3 6 4 1 rfl
  have hr4167 : R.eq 8 2 = false → R.eq 8 4 = false → R.eq 8 18 = false → R.eq 2 4 = false → R.eq 2 18 = false → R.eq 4 18 = false → False := hr4_of hnorain 4 2 1 3 6 rfl
  have hr4168 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 12 = false → R.eq 9 5 = false → R.eq 9 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 6 4 3 2 5 rfl
  have hr4170 : R.eq 19 8 = false → R.eq 19 12 = false → R.eq 19 13 = false → R.eq 8 12 = false → R.eq 8 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 6 4 2 5 3 rfl
  have hr4176 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 6 = false → R.eq 18 19 = false → R.eq 18 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 5 3 6 4 0 rfl
  have hr4038 : R.eq 12 14 = false → R.eq 12 9 = false → R.eq 12 18 = false → R.eq 14 9 = false → R.eq 14 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 2 5 4 3 6 rfl
  have hr4050 : R.eq 12 13 = false → R.eq 12 18 = false → R.eq 12 19 = false → R.eq 13 18 = false → R.eq 13 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 2 5 3 6 4 rfl
  have hr3993 : R.eq 19 9 = false → R.eq 19 3 = false → R.eq 19 1 = false → R.eq 9 3 = false → R.eq 9 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 6 4 3 0 2 rfl
  have hr3992 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 4 2 1 0 rfl
  have c4184 : R.eq 1 4 = false → R.eq 1 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4037; let u2 := hm4128; hr4031 u2 a0 a1 u0 a2 u1
  have c4199 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4040; let u1 := hm4095; let u2 := hm4111; hr4067 u0 a0 a1 u1 a2 u2
  have c4206 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4019; let u2 := hm4064; hr4076 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4211 : R.eq 0 20 = false → R.eq 1 11 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4052; let u1 := hm4097; let u2 := hm4116; hr4084 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4226 : R.eq 1 13 = false → R.eq 1 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4095; let u1 := hm4111; let u2 := hm4139; hr4106 u2 a0 a1 u0 a2 u1
  have c4259 : R.eq 7 13 = false → R.eq 7 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4111; let u2 := hm4140; hr4155 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c4269 : R.eq 2 18 = false → R.eq 4 8 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4037; let u2 := hm4041; hr4167 (R.symmF u2) (R.symmF a1) a2 u0 a0 u1
  have c4270 : R.eq 5 19 = false → R.eq 9 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4083; let u1 := hm4129; let u2 := hm4152; hr4168 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4272 : R.eq 8 13 = false → R.eq 12 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4040; let u1 := hm4095; let u2 := hm4133; hr4170 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c4277 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4111; let u1 := hm4115; let u2 := hm4140; hr4176 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c4281 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4008; let u1 := hm4033; let u2 := hm4039; let u3 := hm4064; let u4 := hm4078; let u5 := hm4095; let u6 := hm4111; let u7 := hm4128; let u8 := hm4139; let u9 := hm4143; let u10 := hm4158; let u11 := R.transF1 (R.symm 14 18 a0) u0; let u12 := R.transF1 (R.symm 14 18 a0) u9; let u13 := R.transF1 (R.symm 14 18 a0) u4; let u14 := R.transF1 (R.symm 14 18 a0) u3; let u15 := R.transF1 a1 u10; let u16 := of_f (fun u_h => c4277 u_h u11 u15); let u17 := of_f (fun u_h => c4259 u_h u12 u15); let u18 := of_f (fun u_h => c4199 u_h u14 u13); let u19 := R.transF1 (R.symm 6 13 u16) u1; let u20 := R.transF1 (R.symm 7 13 u17) u2; let u21 := of_f (fun u_h => c4226 u19 u_h u13); let u22 := R.transF1 u18 u20; let u23 := R.transF1 (R.symm 1 18 u21) (R.symmF u7); c4269 u23 u22 u14
  have c4282 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4040; let u1 := hm4057; let u2 := hm4078; let u3 := hm4095; let u4 := hm4111; let u5 := hm4129; let u6 := hm4133; let u7 := hm4140; let u8 := hm4145; let u9 := hm4158; let u10 := of_t (fun u_h => c4281 u_h a0); let u11 := R.transF1 a0 u9; let u12 := R.transF1 (R.symm 19 20 a0) u6; let u13 := of_f (fun u_h => c4206 u_h u12 u10); let u14 := R.transF1 (R.symm 8 18 u13) (R.symmF u0); let u15 := R.symm 12 9 (r4_1 hr4038 u2 u14 (R.symmF u1) u10 u8); let u16 := r4_2 hr4050 u3 u14 u4 u11 u7; R.transC u15 u16 u5
  have c4283 : R.eq 12 18 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4057; let u1 := hm4078; let u2 := hm4095; let u3 := hm4111; let u4 := hm4129; let u5 := hm4140; let u6 := hm4145; let u7 := R.symm 12 9 (r4_1 hr4038 u1 a0 (R.symmF u0) a2 u6); let u8 := r4_2 hr4050 u2 a0 u3 a1 u5; R.transC u7 u8 u4
  have c4284 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4040; let u1 := hm4140; let u2 := hm4158; let u3 := of_f (fun u_h => c4283 u_h a0 a1); let u4 := R.transF2 (R.symm 12 18 u3) u1; let u5 := R.transF1 (R.symm 12 18 u3) u0; let u6 := of_f (fun u_h => c4272 u_h u4 a0); let u7 := of_f (fun u_h => c4206 u5 u_h a1); R.transC (R.symm 8 13 u6) u7 u2
  have c4285 : R.eq 13 19 = true → False := fun a0 => let u0 := hm4015; let u1 := hm4019; let u2 := hm4037; let u3 := hm4041; let u4 := hm4063; let u5 := hm4066; let u6 := hm4095; let u7 := hm4096; let u8 := hm4097; let u9 := hm4111; let u10 := hm4116; let u11 := hm4128; let u12 := hm4129; let u13 := hm4133; let u14 := hm4134; let u15 := hm4139; let u16 := hm4140; let u17 := hm4145; let u18 := hm4161; let u19 := of_t (fun u_h => c4282 u_h); let u20 := R.transF1 (R.symm 13 19 a0) u14; let u21 := R.transF1 (R.symm 13 19 a0) u6; let u22 := R.transF1 a0 u13; let u23 := R.transF1 (R.symm 13 19 a0) u0; let u24 := of_f (fun u_h => c4270 u23 u_h u21); let u25 := R.transF1 u24 u15; let u26 := R.transF2 u24 u17; let u27 := of_f (fun u_h => c4199 u22 u_h u26); let u28 := R.symm 19 1 (r4_2 hr3993 (R.symmF u12) (R.symmF u20) (R.symmF u5) (R.symmF u25) (R.symmF u18)); let u29 := R.transF2 (R.symm 8 18 u27) u1; let u30 := R.transF1 (R.symm 8 18 u27) u3; let u31 := R.transF1 (R.symm 1 19 u28) u8; let u32 := R.transF1 (R.symm 1 19 u28) (R.symmF u11); let u33 := R.transF2 (R.symm 1 19 u28) u19; let u34 := R.transF2 (R.symm 1 19 u28) (R.symmF u16); let u35 := R.symm 8 0 (r4_4 hr3992 (R.symmF u13) (R.symmF u32) (R.symmF u31) (R.symmF u3) (R.symmF u4)); let u36 := of_f (fun u_h => c4184 u_h u34 u30); let u37 := R.transF2 (R.symm 0 8 u35) u29; let u38 := R.transF2 (R.symm 1 4 u36) u7; c4211 u37 u38 u33
  exact let u0 := hm4008; let u1 := hm4033; let u2 := hm4039; let u3 := hm4064; let u4 := hm4078; let u5 := hm4095; let u6 := hm4111; let u7 := hm4128; let u8 := hm4139; let u9 := hm4143; let u10 := of_t (fun u_h => c4285 u_h); let u11 := of_f (fun u_h => c4284 u10 u_h); let u12 := R.transF1 (R.symm 14 18 u11) u0; let u13 := R.transF1 (R.symm 14 18 u11) u9; let u14 := R.transF1 (R.symm 14 18 u11) u4; let u15 := R.transF1 (R.symm 14 18 u11) u3; let u16 := of_f (fun u_h => c4277 u_h u12 u10); let u17 := of_f (fun u_h => c4259 u_h u13 u10); let u18 := of_f (fun u_h => c4199 u_h u15 u14); let u19 := R.transF1 (R.symm 6 13 u16) u1; let u20 := R.transF1 (R.symm 7 13 u17) u2; let u21 := R.transF1 u18 u20; let u22 := of_f (fun u_h => c4226 u19 u_h u14); let u23 := of_f (fun u_h => c4269 u_h u21 u15); R.transC u22 (R.symm 2 18 u23) u7

theorem bad24_50 : ¬ PathGood 2 4 (codeToTourney 7 266320) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 266320 c
  have hm4011 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4037 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4179 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4047 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4114 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4130 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4016 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4076 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4075 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4137 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4019 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4158 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm3997 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4012 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4028 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4104 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4148 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4172 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4153 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4155 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4069 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4096 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4163 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4180 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4015 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4035 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4048 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4080 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4109 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm4115 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4117 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4132 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm4133 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4134 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4166 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm4186 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4004 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4161 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr4038 : R.eq 13 5 = false → R.eq 13 1 = false → R.eq 13 6 = false → R.eq 5 1 = false → R.eq 5 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 5 3 2 0 4 rfl
  have hr4081 : R.eq 8 12 = false → R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 13 = false → R.eq 12 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 2 5 3 6 rfl
  have hr4091 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4124 : R.eq 13 5 = false → R.eq 13 2 = false → R.eq 13 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 3 2 1 0 rfl
  have hr4177 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 3 6 4 1 rfl
  have hr4182 : R.eq 17 2 = false → R.eq 17 4 = false → R.eq 17 3 = false → R.eq 2 4 = false → R.eq 2 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 6 2 1 3 0 rfl
  have hr4191 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 12 = false → R.eq 9 5 = false → R.eq 9 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 6 4 3 2 5 rfl
  have hr4192 : R.eq 19 8 = false → R.eq 19 12 = false → R.eq 19 13 = false → R.eq 8 12 = false → R.eq 8 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 6 4 2 5 3 rfl
  have hr4195 : R.eq 8 12 = false → R.eq 8 13 = false → R.eq 8 3 = false → R.eq 12 13 = false → R.eq 12 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 2 5 3 0 rfl
  have hr4057 : R.eq 12 13 = false → R.eq 12 18 = false → R.eq 12 19 = false → R.eq 13 18 = false → R.eq 13 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 2 5 3 6 4 rfl
  have hr4044 : R.eq 12 14 = false → R.eq 12 9 = false → R.eq 12 18 = false → R.eq 14 9 = false → R.eq 14 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 2 5 4 3 6 rfl
  have hr4007 : R.eq 6 8 = false → R.eq 6 12 = false → R.eq 6 13 = false → R.eq 8 12 = false → R.eq 8 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 0 4 2 5 3 rfl
  have hr3994 : R.eq 13 18 = false → R.eq 13 17 = false → R.eq 13 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 5 3 6 2 0 rfl
  have hr4058 : R.eq 17 12 = false → R.eq 17 11 = false → R.eq 17 0 = false → R.eq 12 11 = false → R.eq 12 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 6 2 5 1 0 rfl
  have c4210 : R.eq 1 13 = false → R.eq 5 6 = false → R.eq 6 13 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4037; let u2 := hm4179; hr4038 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) a1 u1
  have c4230 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4114; let u2 := hm4130; hr4081 u0 a0 a1 u1 a2 u2
  have c4236 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4016; let u2 := hm4076; hr4091 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4258 : R.eq 0 5 = false → R.eq 0 13 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4075; let u2 := hm4137; hr4124 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4297 : R.eq 7 13 = false → R.eq 7 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4130; let u2 := hm4158; hr4177 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c4300 : R.eq 2 3 = false → R.eq 3 17 = false → R.eq 4 17 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4012; let u2 := hm4028; hr4182 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4308 : R.eq 5 19 = false → R.eq 9 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4104; let u1 := hm4148; let u2 := hm4172; hr4191 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4309 : R.eq 8 13 = false → R.eq 12 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4114; let u2 := hm4153; hr4192 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c4312 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4114; let u2 := hm4155; hr4195 u0 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u2)
  have c4322 : R.eq 12 18 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4069; let u1 := hm4096; let u2 := hm4114; let u3 := hm4130; let u4 := hm4148; let u5 := hm4158; let u6 := hm4163; let u7 := r4_2 hr4057 u2 a0 u3 a1 u5; let u8 := R.symm 12 9 (r4_1 hr4044 u1 a0 (R.symmF u0) a2 u6); R.transC u8 u7 u4
  have c4323 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4047; let u1 := hm4158; let u2 := hm4180; let u3 := of_f (fun u_h => c4322 u_h a0 a1); let u4 := R.transF2 (R.symm 12 18 u3) u1; let u5 := R.transF1 (R.symm 12 18 u3) u0; let u6 := of_f (fun u_h => c4309 u_h u4 a0); let u7 := of_f (fun u_h => c4236 u5 u_h a1); R.transC (R.symm 8 13 u6) u7 u2
  have c4324 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4011; let u1 := hm4015; let u2 := hm4028; let u3 := hm4035; let u4 := hm4037; let u5 := hm4047; let u6 := hm4048; let u7 := hm4080; let u8 := hm4109; let u9 := hm4114; let u10 := hm4115; let u11 := hm4117; let u12 := hm4130; let u13 := hm4132; let u14 := hm4133; let u15 := hm4134; let u16 := hm4137; let u17 := hm4153; let u18 := hm4163; let u19 := hm4166; let u20 := hm4172; let u21 := hm4186; let u22 := of_f (fun u_h => c4323 u_h a0); let u23 := R.transF1 u22 u17; let u24 := R.transF1 (R.symm 13 19 u22) u9; let u25 := R.transF1 (R.symm 13 19 u22) u0; let u26 := of_f (fun u_h => c4308 u25 u_h u24); let u27 := R.transF1 (R.symm 9 12 u26) u7; let u28 := R.transF1 (R.symm 9 12 u26) u19; let u29 := R.transF2 u26 u18; let u30 := of_f (fun u_h => c4230 u23 u_h u29); let u31 := of_f (fun u_h => c4312 u_h u27 u23); let u32 := r4_2 hr4007 u10 u28 u5 u23 u9; let u33 := R.transF1 (R.symm 8 18 u30) u3; let u34 := R.transF2 (R.symm 8 18 u30) (R.symmF u13); let u35 := R.transF1 u31 u6; let u36 := R.transF2 (R.symm 3 8 u31) u34; let u37 := R.transF1 (R.symm 6 13 u32) u21; let u38 := R.transF1 (R.symm 6 13 u32) u4; let u39 := r4_1 hr3994 u12 (R.symmF u38) (R.symmF u13) (R.symmF u33) (R.symmF u1); let u40 := of_f (fun u_h => c4300 u35 u36 u_h); let u41 := R.transF1 (R.symm 13 17 u39) u37; let u42 := R.transF1 u39 u2; let u43 := of_f (fun u_h => c4258 u_h u37 u42); let u44 := R.transF1 (R.symm 4 17 u40) (R.symmF u11); let u45 := R.symm 12 0 (r4_4 hr4058 (R.symmF u15) (R.symmF u44) (R.symmF u41) (R.symmF u8) (R.symmF u14)); R.transC (R.symm 0 5 u43) u45 u20
  exact let u0 := hm4004; let u1 := hm4035; let u2 := hm4048; let u3 := hm4076; let u4 := hm4096; let u5 := hm4114; let u6 := hm4115; let u7 := hm4130; let u8 := hm4137; let u9 := hm4153; let u10 := hm4161; let u11 := hm4179; let u12 := hm4186; let u13 := of_f (fun u_h => c4324 u_h); let u14 := R.transF1 (R.symm 14 18 u13) u10; let u15 := R.transF1 (R.symm 14 18 u13) u4; let u16 := R.transF1 (R.symm 14 18 u13) u3; let u17 := of_f (fun u_h => c4230 u_h u16 u15); let u18 := R.transF1 (R.symm 8 13 u17) u1; let u19 := R.transF1 (R.symm 8 13 u17) u6; let u20 := R.transF2 u17 u9; let u21 := R.transF1 (R.symm 8 13 u17) u2; let u22 := of_f (fun u_h => c4210 u18 u_h u19); let u23 := of_f (fun u_h => c4297 u_h u14 u20); let u24 := R.transF1 u22 u12; let u25 := R.transF1 (R.symm 7 13 u23) u0; c4258 u24 u25 u21

theorem bad24_51 : ¬ PathGood 2 4 (codeToTourney 7 266269) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 266269 c
  have hm4023 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4043 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4071 : R.eq 3 18 = false := hm2_of hnomono 0 3 6 rfl
  have hm4016 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4183 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4184 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4003 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4045 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4087 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4057 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4119 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4137 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4187 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4004 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4086 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4106 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4102 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4126 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm4009 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4129 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4141 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4160 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4168 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4022 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4140 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm4173 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4109 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4156 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4179 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4112 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4055 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4080 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4094 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4105 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4122 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4142 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4155 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4159 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4171 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr4078 : R.eq 6 3 = false → R.eq 6 18 = false → R.eq 6 20 = false → R.eq 3 18 = false → R.eq 3 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 4 0 3 6 5 rfl
  have hr4084 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 5 3 2 0 rfl
  have hr4085 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4093 : R.eq 8 12 = false → R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 13 = false → R.eq 12 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 2 5 3 6 rfl
  have hr4098 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4099 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 3 = false → R.eq 8 1 = false → R.eq 8 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 5 4 2 0 3 rfl
  have hr4100 : R.eq 20 10 = false → R.eq 20 0 = false → R.eq 20 2 = false → R.eq 10 0 = false → R.eq 10 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 6 5 0 1 2 rfl
  have hr4111 : R.eq 0 2 = false → R.eq 0 12 = false → R.eq 0 14 = false → R.eq 2 12 = false → R.eq 2 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 0 1 2 5 4 rfl
  have hr4200 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 6 = false → R.eq 18 19 = false → R.eq 18 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 5 3 6 4 0 rfl
  have hr4175 : R.eq 9 18 = false → R.eq 9 17 = false → R.eq 9 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 4 3 6 2 0 rfl
  have hr4193 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 12 = false → R.eq 9 5 = false → R.eq 9 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 6 4 3 2 5 rfl
  have hr4196 : R.eq 20 10 = false → R.eq 20 3 = false → R.eq 20 5 = false → R.eq 10 3 = false → R.eq 10 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 6 5 0 3 2 rfl
  have hr4035 : R.eq 18 17 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 17 12 = false → R.eq 17 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 3 6 2 5 4 rfl
  have hr4053 : R.eq 12 14 = false → R.eq 12 9 = false → R.eq 12 18 = false → R.eq 14 9 = false → R.eq 14 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 2 5 4 3 6 rfl
  have hr4020 : R.eq 14 7 = false → R.eq 14 4 = false → R.eq 14 5 = false → R.eq 7 4 = false → R.eq 7 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 5 4 1 3 2 rfl
  have hr4110 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 8 = false → R.eq 18 19 = false → R.eq 18 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 3 6 4 2 rfl
  have c4223 : R.eq 3 20 = false → R.eq 6 18 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4043; let u2 := hm4071; hr4078 (R.symmF u1) a1 a2 u2 a0 u0
  have c4228 : R.eq 1 13 = false → R.eq 1 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4183; let u2 := hm4184; hr4084 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4229 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4045; let u2 := hm4087; hr4085 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4232 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4057; let u1 := hm4119; let u2 := hm4137; hr4093 u0 a0 a1 u1 a2 u2
  have c4234 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4023; let u2 := hm4087; hr4098 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4235 : R.eq 1 14 = false → R.eq 3 8 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4045; let u1 := hm4087; let u2 := hm4187; hr4099 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4236 : R.eq 0 20 = false → R.eq 2 10 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4086; let u2 := hm4106; hr4100 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4240 : R.eq 0 12 = false → R.eq 0 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm4086; let u1 := hm4102; let u2 := hm4126; hr4111 u0 a0 a1 u2 a2 u1
  have c4281 : R.eq 8 18 = false → R.eq 12 18 = false → R.eq 12 19 = false → False := fun a0 a1 _ => let u0 := hm4009; let u1 := hm4045; let u2 := hm4119; let u3 := hm4129; let u4 := hm4137; let u5 := hm4141; let u6 := hm4160; let u7 := hm4168; let u8 := hm4183; let u9 := hm4184; let u10 := hm4187; let u11 := of_f (fun u_h => c4232 u_h a0 a1); let u12 := R.transF2 (R.symm 8 13 u11) u9; let u13 := R.transF1 (R.symm 8 13 u11) u1; let u14 := R.transF2 u11 u6; let u15 := of_f (fun u_h => c4234 a0 u12 u_h); let u16 := R.transF1 (R.symm 14 18 u15) u0; let u17 := R.symm 13 6 (r4_2 hr4200 u4 u14 u7 (R.symmF u16) (R.symmF u5)); let u18 := R.transF2 (R.symm 6 13 u17) u9; let u19 := of_f (fun u_h => c4223 u_h u16 u18); let u20 := R.transF1 (R.symm 3 20 u19) u10; let u21 := R.transF1 (R.symm 3 20 u19) (R.symmF u3); c4228 u13 u20 u21
  have c4285 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4140; let u2 := hm4173; hr4175 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4297 : R.eq 5 19 = false → R.eq 9 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4109; let u1 := hm4156; let u2 := hm4179; hr4193 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4300 : R.eq 3 20 = false → R.eq 5 10 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4112; let u2 := hm4129; hr4196 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4303 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4137; let u1 := hm4141; let u2 := hm4168; hr4200 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c4308 : R.eq 14 18 = true → R.eq 6 20 = false → False := fun a0 a1 => let u0 := hm4009; let u1 := hm4045; let u2 := hm4087; let u3 := hm4102; let u4 := hm4119; let u5 := hm4129; let u6 := hm4137; let u7 := hm4183; let u8 := hm4184; let u9 := hm4187; let u10 := R.transF1 (R.symm 14 18 a0) u0; let u11 := R.transF1 (R.symm 14 18 a0) u2; let u12 := R.transF1 (R.symm 14 18 a0) u3; let u13 := of_f (fun u_h => c4232 u_h u11 u12); let u14 := of_f (fun u_h => c4223 u_h u10 a1); let u15 := R.transF1 (R.symm 3 20 u14) u9; let u16 := R.transF1 (R.symm 8 13 u13) u1; let u17 := R.transF1 (R.symm 3 20 u14) (R.symmF u5); c4228 u16 u15 u17
  have c4310 : R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4022; let u1 := hm4023; let u2 := hm4045; let u3 := hm4055; let u4 := hm4071; let u5 := hm4080; let u6 := hm4087; let u7 := hm4094; let u8 := hm4102; let u9 := hm4105; let u10 := hm4106; let u11 := hm4112; let u12 := hm4122; let u13 := hm4126; let u14 := hm4129; let u15 := hm4140; let u16 := hm4142; let u17 := hm4155; let u18 := hm4156; let u19 := hm4159; let u20 := hm4171; let u21 := hm4173; let u22 := hm4183; let u23 := hm4187; let u24 := R.symm 17 14 (r4_4 hr4035 (R.symmF u15) (R.symmF a0) (R.symmF a1) (R.symmF u16) u8); let u25 := R.symm 12 9 (r4_1 hr4053 u8 a0 (R.symmF u5) a1 u21); let u26 := R.transF1 u24 u0; let u27 := R.transF1 (R.symm 14 17 u24) u5; let u28 := R.transF2 u25 u18; let u29 := of_f (fun u_h => c4281 u_h a0 u28); let u30 := R.transF2 (R.symm 8 18 u29) u1; let u31 := R.transF1 (R.symm 8 18 u29) u2; let u32 := R.transF1 u29 u4; let u33 := of_f (fun u_h => c4229 u26 u_h u30); let u34 := of_f (fun u_h => c4285 u_h u31 u27); let u35 := of_f (fun u_h => c4235 u26 u32 u_h); let u36 := R.transF1 (R.symm 1 20 u33) u12; let u37 := R.transF1 (R.symm 1 20 u33) (R.symmF u23); let u38 := R.transF1 (R.symm 1 20 u33) (R.symmF u17); let u39 := R.transF1 (R.symm 1 20 u33) (R.symmF u22); let u40 := R.transF1 (R.symm 1 9 u34) u12; let u41 := R.transF1 (R.symm 3 14 u35) (R.symmF u11); let u42 := R.transF1 (R.symm 3 14 u35) (R.symmF u14); let u43 := of_f (fun u_h => c4236 u36 u_h u38); let u44 := of_f (fun u_h => c4300 u37 u_h u39); let u45 := R.transF1 (R.symm 9 12 u25) u40; let u46 := R.transF2 (R.symm 2 10 u43) u41; let u47 := R.transF1 (R.symm 2 10 u43) (R.symmF u7); let u48 := R.transF2 (R.symm 5 10 u44) (R.symmF u47); let u49 := of_f (fun u_h => c4240 u45 u_h u46); let u50 := R.symm 14 4 (r4_1 hr4020 (R.symmF u20) (R.symmF u42) (R.symmF u3) (R.symmF u48) u9); R.transC u49 (R.symm 4 14 u50) u19
  have c4311 : R.eq 12 18 = true → False := fun a0 => let u0 := hm4016; let u1 := hm4057; let u2 := hm4102; let u3 := hm4137; let u4 := hm4160; let u5 := hm4168; let u6 := hm4173; let u7 := hm4184; let u8 := R.transF2 (R.symm 12 18 a0) u5; let u9 := R.transF1 (R.symm 12 18 a0) (R.symmF u2); let u10 := R.transF1 (R.symm 12 18 a0) u1; let u11 := R.transF1 a0 u6; let u12 := of_f (fun u_h => c4234 u10 u_h u9); let u13 := of_f (fun u_h => c4297 u_h u11 u8); let u14 := R.transF2 (R.symm 8 20 u12) (R.symmF u7); let u15 := R.transF1 (R.symm 5 19 u13) (R.symmF u0); hr4110 u3 u15 (R.symmF u14) u5 (R.symmF u10) (R.symmF u4)
  exact let u0 := hm4009; let u1 := hm4087; let u2 := hm4119; let u3 := hm4137; let u4 := hm4160; let u5 := hm4184; let u6 := of_t (fun u_h => c4311 u_h); let u7 := of_f (fun u_h => c4310 u6 u_h); let u8 := of_f (fun u_h => c4308 u7 u_h); let u9 := R.transF1 (R.symm 14 18 u7) u0; let u10 := R.transF1 (R.symm 14 18 u7) u1; let u11 := R.transF2 (R.symm 6 20 u8) (R.symmF u5); let u12 := of_f (fun u_h => c4232 u_h u10 u6); let u13 := of_f (fun u_h => c4303 u11 u9 u_h); R.transC u12 u13 u4

theorem bad24_52 : ¬ PathGood 2 4 (codeToTourney 7 266295) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 266295 c
  have hm4025 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4045 : R.eq 4 18 = false := hm2_of hnomono 1 3 6 rfl
  have hm4049 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4051 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4111 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4131 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4006 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4076 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4029 : R.eq 1 15 = false := R.symmF (hm2_of hnomono 6 0 2 rfl)
  have hm4054 : R.eq 15 18 = false := R.symmF (hm2_of hnomono 3 6 0 rfl)
  have hm4164 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm4070 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4169 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4011 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4106 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm4114 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4094 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4150 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4203 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4028 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4165 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4078 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4115 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4004 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4154 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4185 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4134 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4167 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4194 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4041 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4091 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4147 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4151 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4066 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4170 : R.eq 0 15 = false := R.symmF (hm2_of hnomono 6 0 1 rfl)
  have hm4007 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4075 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4080 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4118 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hr4073 : R.eq 7 4 = false → R.eq 7 18 = false → R.eq 7 20 = false → R.eq 4 18 = false → R.eq 4 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 4 1 3 6 5 rfl
  have hr4081 : R.eq 8 12 = false → R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 13 = false → R.eq 12 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 2 5 3 6 rfl
  have hr4088 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4108 : R.eq 18 15 = false → R.eq 18 1 = false → R.eq 18 12 = false → R.eq 15 1 = false → R.eq 15 12 = false → R.eq 1 12 = false → False := hr4_of hnorain 3 6 0 2 5 rfl
  have hr4109 : R.eq 14 9 = false → R.eq 14 18 = false → R.eq 14 15 = false → R.eq 9 18 = false → R.eq 9 15 = false → R.eq 18 15 = false → False := hr4_of hnorain 5 4 3 6 0 rfl
  have hr4139 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 6 5 4 0 rfl
  have hr4142 : R.eq 8 12 = false → R.eq 8 11 = false → R.eq 8 4 = false → R.eq 12 11 = false → R.eq 12 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 4 2 5 1 3 rfl
  have hr4163 : R.eq 12 10 = false → R.eq 12 0 = false → R.eq 12 4 = false → R.eq 10 0 = false → R.eq 10 4 = false → R.eq 0 4 = false → False := hr4_of hnorain 2 5 0 1 3 rfl
  have hr4180 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 3 6 4 1 rfl
  have hr4188 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr4191 : R.eq 19 7 = false → R.eq 19 4 = false → R.eq 19 3 = false → R.eq 7 4 = false → R.eq 7 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 6 4 1 3 0 rfl
  have hr4193 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 5 3 0 1 rfl
  have hr4196 : R.eq 4 18 = false → R.eq 4 20 = false → R.eq 4 14 = false → R.eq 18 20 = false → R.eq 18 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 1 3 6 5 4 rfl
  have hr3993 : R.eq 6 0 = false → R.eq 6 4 = false → R.eq 6 18 = false → R.eq 0 4 = false → R.eq 0 18 = false → R.eq 4 18 = false → False := hr4_of hnorain 4 0 1 3 6 rfl
  have hr4062 : R.eq 12 13 = false → R.eq 12 18 = false → R.eq 12 19 = false → R.eq 13 18 = false → R.eq 13 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 2 5 3 6 4 rfl
  have hr4030 : R.eq 0 4 = false → R.eq 0 18 = false → R.eq 0 19 = false → R.eq 4 18 = false → R.eq 4 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 0 1 3 6 4 rfl
  have hr4022 : R.eq 2 12 = false → R.eq 2 13 = false → R.eq 2 3 = false → R.eq 12 13 = false → R.eq 12 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 1 2 5 3 0 rfl
  have c4228 : R.eq 4 20 = false → R.eq 7 18 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4045; let u2 := hm4049; hr4073 (R.symmF u2) a1 a2 u1 a0 u0
  have c4231 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4051; let u1 := hm4111; let u2 := hm4131; hr4081 u0 a0 a1 u1 a2 u2
  have c4236 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4025; let u2 := hm4076; hr4088 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4249 : R.eq 1 18 = false → R.eq 12 15 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4029; let u1 := hm4054; let u2 := hm4164; hr4108 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4250 : R.eq 9 15 = false → R.eq 14 15 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4054; let u1 := hm4070; let u2 := hm4169; hr4109 (R.symmF u1) a2 a1 u2 a0 (R.symmF u0)
  have c4269 : R.eq 6 18 = false → R.eq 6 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4011; let u2 := hm4025; hr4139 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4272 : R.eq 4 8 = false → R.eq 4 12 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4051; let u1 := hm4106; let u2 := hm4114; hr4142 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4289 : R.eq 0 12 = false → R.eq 4 10 = false → R.eq 4 12 = false → False := fun a0 a1 a2 => let u0 := hm4094; let u1 := hm4150; let u2 := hm4203; hr4163 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4300 : R.eq 7 13 = false → R.eq 7 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4131; let u2 := hm4165; hr4180 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c4306 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4070; let u1 := hm4078; let u2 := hm4115; hr4188 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4308 : R.eq 3 7 = false → R.eq 3 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4028; let u2 := hm4049; hr4191 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4310 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4115; let u1 := hm4154; let u2 := hm4185; hr4193 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4312 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4025; let u2 := hm4045; hr4196 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c4324 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4011; let u2 := hm4045; let u3 := hm4131; let u4 := hm4134; let u5 := hm4150; let u6 := hm4167; let u7 := hm4185; let u8 := hm4194; let u9 := R.transF1 (R.symm 14 18 a0) u6; let u10 := R.transF1 (R.symm 19 20 a1) u4; let u11 := R.transF1 a1 u7; let u12 := of_f (fun u_h => c4300 u_h u9 u11); let u13 := R.transF2 (R.symm 7 13 u12) u7; let u14 := of_f (fun u_h => c4228 u_h u9 u13); let u15 := R.transF1 (R.symm 4 20 u14) u5; let u16 := R.transF1 (R.symm 4 20 u14) u0; let u17 := of_f (fun u_h => c4310 u_h u15 u16); let u18 := R.transF2 (R.symm 0 13 u17) u3; let u19 := R.transF1 (R.symm 14 18 a0) u1; let u20 := R.symm 6 4 (r4_1 hr3993 (R.symmF u8) u19 u5 u18 u2); R.transC (R.symm 4 6 u20) u14 u10
  have c4325 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4041; let u1 := hm4051; let u2 := hm4091; let u3 := hm4111; let u4 := hm4131; let u5 := hm4134; let u6 := hm4147; let u7 := hm4151; let u8 := hm4164; let u9 := hm4165; let u10 := hm4169; let u11 := hm4185; let u12 := of_t (fun u_h => c4324 u_h a0); let u13 := R.transF1 (R.symm 19 20 a0) u5; let u14 := R.transF1 a0 u11; let u15 := R.transF1 (R.symm 19 20 a0) u7; let u16 := of_f (fun u_h => c4236 u_h u15 u12); let u17 := R.transF1 (R.symm 8 18 u16) (R.symmF u1); let u18 := of_f (fun u_h => c4269 u_h u13 u12); let u19 := R.transF1 (R.symm 6 18 u18) u0; let u20 := of_f (fun u_h => c4249 u19 u_h u17); let u21 := R.transF1 (R.symm 12 15 u20) (R.symmF u2); let u22 := of_f (fun u_h => c4250 u_h u21 u12); let u23 := r4_2 hr4062 u3 u17 u4 u14 u9; let u24 := R.trans 15 12 19 (R.symm 12 15 u20) u23; R.transC u22 u24 u6
  have c4326 : R.eq 4 20 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4045; let u2 := hm4131; let u3 := hm4150; let u4 := hm4165; let u5 := of_t (fun u_h => c4325 u_h); let u6 := R.transF1 (R.symm 4 20 a0) u3; let u7 := R.transF1 (R.symm 4 20 a0) u0; let u8 := R.transF2 (R.symm 4 20 a0) (R.symmF u5); let u9 := of_f (fun u_h => c4310 u_h u6 u7); let u10 := R.transF2 (R.symm 0 13 u9) a1; let u11 := r4_1 hr4030 u3 u10 u1 u8 u4; R.transC (R.symm 0 13 u9) u11 u2
  have c4327 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4011; let u2 := hm4041; let u3 := hm4045; let u4 := hm4051; let u5 := hm4066; let u6 := hm4076; let u7 := hm4091; let u8 := hm4150; let u9 := hm4164; let u10 := hm4169; let u11 := hm4170; let u12 := hm4194; let u13 := of_t (fun u_h => c4326 u_h a0); let u14 := of_f (fun u_h => c4312 u_h u13 a1); let u15 := R.transF1 (R.symm 4 14 u14) u8; let u16 := R.transF1 (R.symm 4 14 u14) u0; let u17 := R.transF2 (R.symm 4 14 u14) (R.symmF u1); let u18 := R.transF2 (R.symm 4 14 u14) (R.symmF u7); let u19 := R.transF2 (R.symm 4 14 u14) (R.symmF u6); let u20 := of_f (fun u_h => c4306 u_h u15 u16); let u21 := of_f (fun u_h => c4272 u19 u18 u_h); let u22 := R.transF2 u20 u11; let u23 := R.transF2 (R.symm 0 9 u20) u10; let u24 := R.transF2 (R.symm 8 11 u21) u5; let u25 := of_f (fun u_h => c4250 u22 u_h a1); let u26 := r4_2 hr3993 (R.symmF u12) (R.symmF u17) u8 u23 u3; let u27 := of_f (fun u_h => c4236 u_h u24 a1); let u28 := R.transF1 (R.symm 14 15 u25) u7; let u29 := R.transF1 (R.symm 6 18 u26) u2; let u30 := R.transF1 (R.symm 8 18 u27) (R.symmF u4); c4249 u29 u28 u30
  have c4328 : R.eq 4 14 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4011; let u2 := hm4041; let u3 := hm4045; let u4 := hm4051; let u5 := hm4066; let u6 := hm4076; let u7 := hm4091; let u8 := hm4150; let u9 := hm4164; let u10 := hm4169; let u11 := hm4170; let u12 := hm4194; let u13 := R.transF1 (R.symm 4 14 a0) u8; let u14 := R.transF1 (R.symm 4 14 a0) u0; let u15 := R.transF2 (R.symm 4 14 a0) (R.symmF u1); let u16 := R.transF2 (R.symm 4 14 a0) (R.symmF u7); let u17 := R.transF2 (R.symm 4 14 a0) (R.symmF u6); let u18 := of_f (fun u_h => c4306 u_h u13 u14); let u19 := of_f (fun u_h => c4272 u17 u16 u_h); let u20 := R.transF2 u18 u11; let u21 := R.transF2 (R.symm 0 9 u18) u10; let u22 := R.transF2 (R.symm 8 11 u19) u5; let u23 := of_f (fun u_h => c4250 u20 u_h a1); let u24 := r4_2 hr3993 (R.symmF u12) (R.symmF u15) u8 u21 u3; let u25 := of_f (fun u_h => c4236 u_h u22 a1); let u26 := R.transF1 (R.symm 14 15 u23) u7; let u27 := R.transF1 (R.symm 6 18 u24) u2; let u28 := R.transF1 (R.symm 8 18 u25) (R.symmF u4); c4249 u27 u26 u28
  have c4329 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4004; let u1 := hm4007; let u2 := hm4075; let u3 := hm4080; let u4 := hm4111; let u5 := hm4118; let u6 := hm4150; let u7 := hm4154; let u8 := hm4203; let u9 := of_t (fun u_h => c4325 u_h); let u10 := of_f (fun u_h => c4327 u_h a0); let u11 := of_t (fun u_h => c4328 u_h a0); let u12 := of_f (fun u_h => c4312 u11 u_h a0); let u13 := R.transF1 (R.symm 13 19 u10) u7; let u14 := R.transF1 (R.symm 4 20 u12) u6; let u15 := R.transF1 (R.symm 4 20 u12) u0; let u16 := R.transF2 (R.symm 4 20 u12) (R.symmF u9); let u17 := R.transF2 (R.symm 4 20 u12) (R.symmF u1); let u18 := of_f (fun u_h => c4308 u_h u13 u16); let u19 := of_f (fun u_h => c4310 u_h u14 u15); let u20 := R.transF1 u18 u3; let u21 := R.transF1 (R.symm 0 13 u19) (R.symmF u2); let u22 := R.transF2 (R.symm 0 13 u19) (R.symmF u4); let u23 := R.symm 12 3 (r4_4 hr4022 u5 u21 u20 u4 (R.symmF u7)); let u24 := of_f (fun u_h => c4289 u22 u17 u_h); R.transC u23 (R.symm 4 12 u24) u0
  exact let u0 := hm4076; let u1 := hm4091; let u2 := hm4111; let u3 := hm4131; let u4 := hm4151; let u5 := hm4167; let u6 := hm4185; let u7 := of_f (fun u_h => c4329 u_h); let u8 := R.transF1 (R.symm 14 18 u7) u5; let u9 := R.transF1 (R.symm 14 18 u7) u0; let u10 := R.transF1 (R.symm 14 18 u7) u1; let u11 := of_f (fun u_h => c4231 u_h u9 u10); let u12 := R.transF2 u11 u4; let u13 := of_t (fun u_h => c4326 u_h u12); let u14 := of_f (fun u_h => c4300 u_h u8 u12); let u15 := of_f (fun u_h => c4228 u13 u8 u_h); R.transC (R.symm 7 13 u14) u15 u6

theorem bad24_53 : ¬ PathGood 2 4 (codeToTourney 7 49824) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 49824 c
  have hm4012 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4050 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4126 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4045 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4048 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4053 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4028 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4078 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4112 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4030 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4159 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4002 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm4085 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4088 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm4101 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4104 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm4105 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4115 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm4124 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4138 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4148 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4157 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4175 : R.eq 7 14 = false := hm2_of hnomono 1 4 5 rfl
  have hm4176 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4180 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4184 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4189 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4202 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4018 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4122 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm3996 : R.eq 15 17 = false := hm2_of hnomono 0 6 2 rfl
  have hm4027 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4137 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4179 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm3998 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4082 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4108 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4158 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4026 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4049 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4163 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4062 : R.eq 8 5 = false → R.eq 8 3 = false → R.eq 8 15 = false → R.eq 5 3 = false → R.eq 5 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 4 2 3 0 6 rfl
  have hr4064 : R.eq 15 18 = false → R.eq 15 4 = false → R.eq 15 7 = false → R.eq 18 4 = false → R.eq 18 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 0 6 3 1 4 rfl
  have hr4096 : R.eq 17 5 = false → R.eq 17 9 = false → R.eq 17 14 = false → R.eq 5 9 = false → R.eq 5 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 6 2 3 4 5 rfl
  have hr4100 : R.eq 15 19 = false → R.eq 15 8 = false → R.eq 15 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 0 6 4 2 3 rfl
  have hr4181 : R.eq 15 20 = false → R.eq 15 13 = false → R.eq 15 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 0 6 5 3 4 rfl
  have hr4121 : R.eq 15 18 = false → R.eq 15 9 = false → R.eq 15 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 0 6 3 4 5 rfl
  have hr4075 : R.eq 14 13 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 5 3 1 0 rfl
  have hr4007 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 4 5 3 1 rfl
  have hr4006 : R.eq 12 2 = false → R.eq 12 0 = false → R.eq 12 15 = false → R.eq 2 0 = false → R.eq 2 15 = false → R.eq 0 15 = false → False := hr4_of hnorain 5 2 1 0 6 rfl
  have hr4123 : R.eq 9 14 = false → R.eq 9 10 = false → R.eq 9 15 = false → R.eq 14 10 = false → R.eq 14 15 = false → R.eq 10 15 = false → False := hr4_of hnorain 3 4 5 0 6 rfl
  have hr4168 : R.eq 15 17 = false → R.eq 15 2 = false → R.eq 15 7 = false → R.eq 17 2 = false → R.eq 17 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 0 6 2 1 4 rfl
  have hr4195 : R.eq 4 0 = false → R.eq 4 15 = false → R.eq 4 19 = false → R.eq 0 15 = false → R.eq 0 19 = false → R.eq 15 19 = false → False := hr4_of hnorain 3 1 0 6 4 rfl
  have hr4206 : R.eq 19 14 = false → R.eq 19 12 = false → R.eq 19 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 4 5 2 1 rfl
  have hr4207 : R.eq 15 19 = false → R.eq 15 14 = false → R.eq 15 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 0 6 4 5 3 rfl
  have hr4021 : R.eq 7 6 = false → R.eq 7 15 = false → R.eq 7 20 = false → R.eq 6 15 = false → R.eq 6 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 1 4 0 6 5 rfl
  have hr4025 : R.eq 15 20 = false → R.eq 15 12 = false → R.eq 15 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 0 6 5 2 3 rfl
  have hr3997 : R.eq 14 13 = false → R.eq 14 3 = false → R.eq 14 15 = false → R.eq 13 3 = false → R.eq 13 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 4 5 3 0 6 rfl
  have c4227 : R.eq 3 8 = false → R.eq 5 15 = false → R.eq 8 15 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4050; let u2 := hm4126; hr4062 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4229 : R.eq 4 15 = false → R.eq 7 15 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4045; let u1 := hm4048; let u2 := hm4053; hr4064 u2 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u1
  have c4249 : R.eq 5 14 = false → R.eq 9 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4078; let u2 := hm4112; hr4096 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4253 : R.eq 5 15 = false → R.eq 8 15 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4050; let u2 := hm4159; hr4100 u0 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c4258 : R.eq 6 20 = false → R.eq 9 15 = false → R.eq 9 20 = false → False := fun _ a1 a2 => let u0 := hm4002; let u1 := hm4030; let u2 := hm4045; let u3 := hm4053; let u4 := hm4078; let u5 := hm4085; let u6 := hm4088; let u7 := hm4101; let u8 := hm4104; let u9 := hm4105; let u10 := hm4115; let u11 := hm4124; let u12 := hm4138; let u13 := hm4148; let u14 := hm4157; let u15 := hm4159; let u16 := hm4175; let u17 := hm4176; let u18 := hm4180; let u19 := hm4184; let u20 := hm4189; let u21 := hm4202; let u22 := R.symm 15 13 (r4_1 hr4181 u10 (R.symmF a1) (R.symmF u20) (R.symmF a2) (R.symmF u7)); let u23 := R.transF1 u22 u18; let u24 := R.transF1 (R.symm 13 15 u22) u12; let u25 := R.transF2 (R.symm 13 15 u22) u1; let u26 := R.transF1 (R.symm 13 15 u22) (R.symmF u21); let u27 := R.symm 18 14 (r4_4 hr4121 u3 (R.symmF a1) (R.symmF u26) (R.symmF u17) u4); let u28 := R.transF1 u27 u2; let u29 := R.transF1 (R.symm 14 18 u27) u16; let u30 := R.symm 14 0 (r4_2 hr4075 (R.symmF u21) (R.symmF u28) (R.symmF u12) (R.symmF u23) (R.symmF u14)); let u31 := R.symm 19 4 (r4_2 hr4007 (R.symmF u13) (R.symmF u25) (R.symmF u21) (R.symmF u28) (R.symmF u12)); let u32 := of_f (fun u_h => c4229 u24 u_h u29); let u33 := R.transF2 (R.symm 0 14 u30) (R.symmF u8); let u34 := R.transF1 (R.symm 4 19 u31) (R.symmF u9); let u35 := R.transF1 (R.symm 7 15 u32) u6; let u36 := R.transF1 (R.symm 7 15 u32) (R.symmF u0); let u37 := r4_2 hr4006 (R.symmF u11) (R.symmF u33) (R.symmF u5) u35 u18; let u38 := of_f (fun u_h => c4253 u_h u36 u34); R.transC u38 (R.symm 12 15 u37) u19
  have c4266 : R.eq 9 15 = false → R.eq 14 15 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4078; let u2 := hm4176; hr4121 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4267 : R.eq 9 10 = false → R.eq 9 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4078; let u2 := hm4122; hr4123 u1 a0 a1 (R.symmF u0) a2 u2
  have c4301 : R.eq 2 15 = false → R.eq 7 15 = false → R.eq 7 17 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4027; let u2 := hm4088; hr4168 u0 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u2
  have c4308 : R.eq 9 15 = false → R.eq 13 15 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4101; let u1 := hm4115; let u2 := hm4189; hr4181 u1 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u0)
  have c4320 : R.eq 0 19 = false → R.eq 4 15 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4157; let u2 := hm4180; hr4195 (R.symmF u1) a1 a2 u2 a0 u0
  have c4330 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4104; let u1 := hm4124; let u2 := hm4148; hr4206 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4331 : R.eq 13 15 = false → R.eq 14 15 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4148; let u2 := hm4202; hr4207 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4335 : R.eq 9 20 = false → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4078; let u1 := hm4101; let u2 := hm4115; let u3 := hm4137; let u4 := hm4179; let u5 := hm4189; let u6 := R.transF1 (R.symm 19 20 a1) u3; let u7 := R.transF1 a1 u5; let u8 := of_f (fun u_h => c4258 u6 u_h a0); let u9 := R.transF1 (R.symm 9 15 u8) (R.symmF u0); let u10 := R.transF1 (R.symm 9 15 u8) (R.symmF u1); c4331 u10 u9 u7
  have c4336 : R.eq 19 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4082; let u2 := hm4104; let u3 := hm4105; let u4 := hm4108; let u5 := hm4112; let u6 := hm4115; let u7 := hm4158; let u8 := hm4175; let u9 := hm4176; let u10 := hm4179; let u11 := hm4184; let u12 := of_f (fun u_h => c4335 u_h a0); let u13 := R.transF1 (R.symm 9 20 u12) (R.symmF u9); let u14 := R.transF1 (R.symm 9 20 u12) u10; let u15 := R.transF2 (R.symm 9 20 u12) (R.symmF u0); let u16 := R.transF2 (R.symm 9 20 u12) (R.symmF u6); let u17 := R.transF1 (R.symm 9 20 u12) u5; let u18 := of_f (fun u_h => c4267 u15 u16 u_h); let u19 := R.transF1 (R.symm 14 15 u18) u8; let u20 := R.transF1 (R.symm 14 15 u18) u2; let u21 := r4_2 hr4021 (R.symmF u7) u19 u4 u14 u6; let u22 := R.symm 15 5 (r4_2 hr4025 u6 (R.symmF u20) (R.symmF u1) (R.symmF u17) (R.symmF u11)); let u23 := R.transF2 (R.symm 7 20 u21) (R.symmF u13); let u24 := R.transF1 (R.symm 5 15 u22) u3; c4229 u24 u19 u23
  have c4337 : R.eq 9 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4082; let u2 := hm4104; let u3 := hm4105; let u4 := hm4108; let u5 := hm4112; let u6 := hm4115; let u7 := hm4158; let u8 := hm4175; let u9 := hm4176; let u10 := hm4179; let u11 := hm4184; let u12 := R.transF1 (R.symm 9 20 a0) (R.symmF u9); let u13 := R.transF1 (R.symm 9 20 a0) u10; let u14 := R.transF2 (R.symm 9 20 a0) (R.symmF u0); let u15 := R.transF2 (R.symm 9 20 a0) (R.symmF u6); let u16 := R.transF1 (R.symm 9 20 a0) u5; let u17 := of_f (fun u_h => c4267 u14 u15 u_h); let u18 := R.transF1 (R.symm 14 15 u17) u8; let u19 := R.transF1 (R.symm 14 15 u17) u2; let u20 := R.symm 15 5 (r4_2 hr4025 u6 (R.symmF u19) (R.symmF u1) (R.symmF u16) (R.symmF u11)); let u21 := r4_2 hr4021 (R.symmF u7) u18 u4 u13 u6; let u22 := R.transF1 (R.symm 5 15 u20) u3; let u23 := of_f (fun u_h => c4229 u22 u18 u_h); R.transC (R.symm 7 18 u23) u21 u12
  have c4338 : R.eq 9 15 = false → False := fun a0 => let u0 := hm4002; let u1 := hm4030; let u2 := hm4045; let u3 := hm4085; let u4 := hm4088; let u5 := hm4104; let u6 := hm4105; let u7 := hm4124; let u8 := hm4138; let u9 := hm4148; let u10 := hm4157; let u11 := hm4159; let u12 := hm4175; let u13 := hm4176; let u14 := hm4180; let u15 := hm4184; let u16 := hm4189; let u17 := hm4202; let u18 := of_t (fun u_h => c4337 u_h); let u19 := of_f (fun u_h => c4308 a0 u_h u18); let u20 := R.transF1 u19 u14; let u21 := R.transF1 (R.symm 13 15 u19) u8; let u22 := R.transF2 (R.symm 13 15 u19) u1; let u23 := R.transF1 (R.symm 13 15 u19) (R.symmF u17); let u24 := of_f (fun u_h => c4266 a0 u23 u_h); let u25 := R.transF1 u24 u2; let u26 := R.transF1 (R.symm 14 18 u24) u12; let u27 := R.symm 19 4 (r4_2 hr4007 (R.symmF u9) (R.symmF u22) (R.symmF u17) (R.symmF u25) (R.symmF u8)); let u28 := R.transF1 (R.symm 4 19 u27) (R.symmF u6); let u29 := R.symm 14 0 (r4_2 hr4075 (R.symmF u17) (R.symmF u25) (R.symmF u8) (R.symmF u20) (R.symmF u10)); let u30 := of_f (fun u_h => c4229 u21 u_h u26); let u31 := R.transF2 (R.symm 0 14 u29) (R.symmF u5); let u32 := R.transF1 (R.symm 7 15 u30) u4; let u33 := R.transF1 (R.symm 7 15 u30) (R.symmF u0); let u34 := of_f (fun u_h => c4253 u_h u33 u28); let u35 := r4_2 hr4006 (R.symmF u7) (R.symmF u31) (R.symmF u3) u32 u14; R.transC u34 (R.symm 12 15 u35) u15
  exact let u0 := hm3996; let u1 := hm4012; let u2 := hm4026; let u3 := hm4048; let u4 := hm4049; let u5 := hm4078; let u6 := hm4082; let u7 := hm4085; let u8 := hm4101; let u9 := hm4105; let u10 := hm4112; let u11 := hm4115; let u12 := hm4124; let u13 := hm4126; let u14 := hm4148; let u15 := hm4159; let u16 := hm4163; let u17 := hm4175; let u18 := hm4184; let u19 := hm4202; let u20 := of_t (fun u_h => c4336 u_h); let u21 := of_f (fun u_h => c4338 u_h); let u22 := R.transF1 (R.symm 9 15 u21) (R.symmF u5); let u23 := R.transF1 (R.symm 9 15 u21) u10; let u24 := R.transF1 (R.symm 9 15 u21) u2; let u25 := R.transF1 (R.symm 9 15 u21) (R.symmF u8); let u26 := R.transF2 (R.symm 9 15 u21) u0; let u27 := of_f (fun u_h => c4227 u_h u23 u24); let u28 := of_f (fun u_h => c4253 u23 u24 u_h); let u29 := R.symm 14 3 (r4_1 hr3997 (R.symmF u19) u22 (R.symmF u16) u25 u1); let u30 := R.transF1 u27 u4; let u31 := R.transF2 (R.symm 5 19 u28) u20; let u32 := R.transF2 (R.symm 5 19 u28) (R.symmF u14); let u33 := R.transF1 (R.symm 5 19 u28) u9; let u34 := R.transF1 (R.symm 5 19 u28) (R.symmF u18); let u35 := R.transF1 (R.symm 3 14 u29) u30; let u36 := R.symm 15 12 (r4_1 hr4025 u11 (R.symmF u23) (R.symmF u6) (R.symmF u31) (R.symmF u18)); let u37 := of_f (fun u_h => c4249 u32 u26 u_h); let u38 := of_f (fun u_h => c4330 u35 u_h u34); let u39 := R.transF1 (R.symm 12 15 u36) u12; let u40 := R.transF1 (R.symm 14 17 u37) u17; let u41 := R.transF1 (R.symm 2 19 u38) u7; let u42 := of_f (fun u_h => c4301 u39 u_h u40); let u43 := of_f (fun u_h => c4320 u41 u_h u33); R.transC u43 (R.symm 7 15 u42) u3

theorem bad24_54 : ¬ PathGood 2 4 (codeToTourney 7 82528) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 82528 c
  have hm4001 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4029 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm4196 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4003 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4087 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4152 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4088 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4090 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4106 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4125 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4053 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4068 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4127 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4134 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4180 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4185 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4070 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4153 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4197 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4028 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4007 : R.eq 6 14 = false := hm2_of hnomono 0 4 5 rfl
  have hm4009 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4018 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4036 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4109 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm4110 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4146 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4159 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4161 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4166 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4189 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4067 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4072 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4097 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4147 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4176 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4027 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4019 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4040 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4042 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4131 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4160 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4173 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hr4044 : R.eq 16 20 = false → R.eq 16 10 = false → R.eq 16 6 = false → R.eq 20 10 = false → R.eq 20 6 = false → R.eq 10 6 = false → False := hr4_of hnorain 1 6 5 0 4 rfl
  have hr4052 : R.eq 9 14 = false → R.eq 9 11 = false → R.eq 9 16 = false → R.eq 14 11 = false → R.eq 14 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 3 4 5 1 6 rfl
  have hr4089 : R.eq 7 16 = false → R.eq 7 20 = false → R.eq 7 12 = false → R.eq 16 20 = false → R.eq 16 12 = false → R.eq 20 12 = false → False := hr4_of hnorain 4 1 6 5 2 rfl
  have hr4145 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 16 = false → R.eq 9 7 = false → R.eq 9 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 5 3 4 1 6 rfl
  have hr4149 : R.eq 6 8 = false → R.eq 6 2 = false → R.eq 6 16 = false → R.eq 8 2 = false → R.eq 8 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 0 4 2 1 6 rfl
  have hr4158 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 3 = false → R.eq 12 5 = false → R.eq 12 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 5 2 3 0 rfl
  have hr4167 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 7 = false → R.eq 13 9 = false → R.eq 13 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 6 5 3 4 1 rfl
  have hr4175 : R.eq 16 19 = false → R.eq 16 14 = false → R.eq 16 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 1 6 4 5 3 rfl
  have hr4177 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 6 5 3 4 2 rfl
  have hr4117 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr4079 : R.eq 16 18 = false → R.eq 16 9 = false → R.eq 16 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 1 6 3 4 5 rfl
  have hr4014 : R.eq 16 18 = false → R.eq 16 3 = false → R.eq 16 6 = false → R.eq 18 3 = false → R.eq 18 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 1 6 3 0 4 rfl
  have hr4045 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 6 = false → R.eq 11 0 = false → R.eq 11 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 6 5 1 0 4 rfl
  have hr4013 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 4 5 3 1 rfl
  have hr4064 : R.eq 7 16 = false → R.eq 7 20 = false → R.eq 7 13 = false → R.eq 16 20 = false → R.eq 16 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 4 1 6 5 3 rfl
  have hr4041 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 6 = false → R.eq 12 1 = false → R.eq 12 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 6 5 2 0 4 rfl
  have c4211 : R.eq 6 16 = false → R.eq 6 20 = false → R.eq 10 16 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4029; let u2 := hm4196; hr4044 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4215 : R.eq 9 11 = false → R.eq 9 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4087; let u2 := hm4152; hr4052 u1 a0 a1 (R.symmF u2) a2 u0
  have c4236 : R.eq 7 12 = false → R.eq 7 20 = false → R.eq 12 16 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4090; let u2 := hm4196; hr4089 u0 a1 a0 u2 (R.symmF a2) (R.symmF u1)
  have c4278 : R.eq 7 13 = false → R.eq 9 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4106; let u2 := hm4125; hr4145 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4280 : R.eq 2 6 = false → R.eq 6 16 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4068; let u2 := hm4127; hr4149 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4287 : R.eq 3 12 = false → R.eq 3 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4090; let u1 := hm4134; let u2 := hm4180; hr4158 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4292 : R.eq 7 13 = false → R.eq 7 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4106; let u1 := hm4125; let u2 := hm4185; hr4167 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4299 : R.eq 13 16 = false → R.eq 14 16 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4070; let u1 := hm4153; let u2 := hm4197; hr4175 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4300 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4106; let u2 := hm4185; hr4177 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4326 : R.eq 14 16 = true → R.eq 19 20 = true → False := fun a0 _ => let u0 := hm4007; let u1 := hm4009; let u2 := hm4018; let u3 := hm4036; let u4 := hm4087; let u5 := hm4090; let u6 := hm4109; let u7 := hm4110; let u8 := hm4146; let u9 := hm4159; let u10 := hm4161; let u11 := hm4166; let u12 := hm4180; let u13 := hm4185; let u14 := hm4189; let u15 := hm4196; let u16 := hm4197; let u17 := R.transF1 (R.symm 14 16 a0) u0; let u18 := R.transF1 (R.symm 14 16 a0) u2; let u19 := R.transF1 (R.symm 14 16 a0) u16; let u20 := R.transF1 (R.symm 14 16 a0) u4; let u21 := of_f (fun u_h => c4211 u17 u_h u18); let u22 := of_f (fun u_h => c4278 u_h u20 u19); let u23 := R.transF1 (R.symm 6 20 u21) u14; let u24 := R.transF1 (R.symm 6 20 u21) (R.symmF u10); let u25 := R.transF1 (R.symm 7 13 u22) u1; let u26 := R.symm 20 4 (r4_1 hr4117 (R.symmF u13) (R.symmF u23) (R.symmF u8) (R.symmF u25) (R.symmF u9)); let u27 := R.transF1 (R.symm 14 16 a0) u6; let u28 := R.transF1 (R.symm 6 20 u21) u3; let u29 := R.transF1 u22 u11; let u30 := of_f (fun u_h => c4236 u_h u24 u27); let u31 := R.transF1 (R.symm 4 20 u26) (R.symmF u7); let u32 := of_f (fun u_h => c4287 u_h u28 u31); R.transC u32 (R.symm 7 12 u30) u29
  have c4327 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4003; let u1 := hm4007; let u2 := hm4009; let u3 := hm4036; let u4 := hm4067; let u5 := hm4072; let u6 := hm4087; let u7 := hm4088; let u8 := hm4097; let u9 := hm4106; let u10 := hm4147; let u11 := hm4152; let u12 := hm4161; let u13 := hm4166; let u14 := hm4176; let u15 := hm4185; let u16 := hm4189; let u17 := hm4197; let u18 := of_t (fun u_h => c4326 u_h a0); let u19 := R.transF1 a0 u15; let u20 := of_f (fun u_h => c4299 u_h u18 u19); let u21 := R.transF1 (R.symm 13 16 u20) u13; let u22 := R.transF1 u20 u7; let u23 := R.transF1 (R.symm 13 16 u20) u9; let u24 := of_f (fun u_h => c4215 u_h u23 u18); let u25 := R.symm 18 14 (r4_4 hr4079 u8 (R.symmF u23) (R.symmF u18) (R.symmF u14) u6); let u26 := R.transF2 (R.symm 9 11 u24) u5; let u27 := R.transF1 (R.symm 14 18 u25) u1; let u28 := of_f (fun u_h => c4292 u22 u_h u26); let u29 := R.symm 16 6 (r4_2 hr4014 u8 (R.symmF u21) (R.symmF u4) (R.symmF u27) u3); let u30 := R.transF1 (R.symm 7 20 u28) u2; let u31 := R.transF1 (R.symm 7 20 u28) u12; let u32 := R.transF2 (R.symm 6 16 u29) (R.symmF u0); hr4045 (R.symmF u5) (R.symmF u30) (R.symmF u31) (R.symmF u10) (R.symmF u32) u16
  have c4328 : R.eq 14 16 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4003; let u1 := hm4007; let u2 := hm4009; let u3 := hm4036; let u4 := hm4067; let u5 := hm4072; let u6 := hm4087; let u7 := hm4088; let u8 := hm4097; let u9 := hm4106; let u10 := hm4147; let u11 := hm4152; let u12 := hm4161; let u13 := hm4166; let u14 := hm4176; let u15 := hm4185; let u16 := hm4189; let u17 := hm4197; let u18 := of_f (fun u_h => c4299 u_h a0 a1); let u19 := R.transF1 (R.symm 13 16 u18) u13; let u20 := R.transF1 u18 u7; let u21 := R.transF1 (R.symm 13 16 u18) u9; let u22 := of_f (fun u_h => c4215 u_h u21 a0); let u23 := R.symm 18 14 (r4_4 hr4079 u8 (R.symmF u21) (R.symmF a0) (R.symmF u14) u6); let u24 := R.transF2 (R.symm 9 11 u22) u5; let u25 := R.transF1 (R.symm 14 18 u23) u1; let u26 := of_f (fun u_h => c4292 u20 u_h u24); let u27 := R.transF1 (R.symm 7 20 u26) u2; let u28 := R.transF1 (R.symm 7 20 u26) u12; let u29 := R.symm 11 6 (r4_4 hr4045 (R.symmF u5) (R.symmF u27) (R.symmF u28) (R.symmF u10) u16); let u30 := R.transF2 (R.symm 6 11 u29) u0; hr4014 u8 (R.symmF u19) (R.symmF u30) (R.symmF u4) (R.symmF u25) u3
  have c4329 : R.eq 13 19 = false → False := fun a0 => let u0 := hm4007; let u1 := hm4009; let u2 := hm4018; let u3 := hm4027; let u4 := hm4087; let u5 := hm4146; let u6 := hm4153; let u7 := hm4159; let u8 := hm4185; let u9 := hm4189; let u10 := hm4196; let u11 := hm4197; let u12 := of_t (fun u_h => c4327 u_h); let u13 := of_f (fun u_h => c4328 u_h a0); let u14 := R.transF1 (R.symm 14 16 u13) u0; let u15 := R.transF1 (R.symm 14 16 u13) u2; let u16 := R.transF1 u13 u3; let u17 := R.transF1 (R.symm 14 16 u13) u11; let u18 := R.transF1 (R.symm 14 16 u13) u4; let u19 := of_f (fun u_h => c4278 u_h u18 u17); let u20 := of_f (fun u_h => c4211 u14 u_h u15); let u21 := R.symm 19 4 (r4_2 hr4013 (R.symmF u6) (R.symmF a0) (R.symmF u11) (R.symmF u16) (R.symmF u5)); let u22 := R.transF1 (R.symm 7 13 u19) u1; let u23 := R.transF1 (R.symm 6 20 u20) u9; let u24 := R.transF2 (R.symm 4 19 u21) u12; hr4117 (R.symmF u8) (R.symmF u24) (R.symmF u23) (R.symmF u5) (R.symmF u22) (R.symmF u7)
  exact let u0 := hm4003; let u1 := hm4009; let u2 := hm4019; let u3 := hm4028; let u4 := hm4040; let u5 := hm4042; let u6 := hm4070; let u7 := hm4072; let u8 := hm4088; let u9 := hm4090; let u10 := hm4125; let u11 := hm4131; let u12 := hm4147; let u13 := hm4160; let u14 := hm4161; let u15 := hm4173; let u16 := hm4185; let u17 := hm4189; let u18 := hm4196; let u19 := of_f (fun u_h => c4329 u_h); let u20 := R.transF1 u19 u13; let u21 := R.transF2 (R.symm 13 19 u19) (R.symmF u6); let u22 := R.transF1 u19 u2; let u23 := r4_1 hr4064 u8 u22 u18 (R.symmF u21) (R.symmF u16); let u24 := of_f (fun u_h => c4278 u22 u_h u21); let u25 := R.transF1 (R.symm 7 20 u23) u1; let u26 := R.transF1 (R.symm 7 20 u23) u14; let u27 := R.transF1 (R.symm 7 20 u23) (R.symmF u10); let u28 := R.transF1 (R.symm 9 16 u24) u3; let u29 := R.symm 11 6 (r4_4 hr4045 (R.symmF u7) (R.symmF u25) (R.symmF u26) (R.symmF u12) u17); let u30 := of_f (fun u_h => c4300 u20 u_h u27); let u31 := R.transF2 (R.symm 6 11 u29) u0; let u32 := R.transF1 (R.symm 8 20 u30) u4; let u33 := of_f (fun u_h => c4280 u_h u31 u28); let u34 := R.symm 12 6 (r4_4 hr4041 (R.symmF u9) (R.symmF u32) (R.symmF u26) (R.symmF u15) u5); R.transC u33 u34 u11

theorem bad24_55 : ¬ PathGood 2 4 (codeToTourney 7 148048) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 148048 c
  have hm4037 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4058 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4110 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4034 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4127 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4186 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4089 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4109 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm4165 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4093 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4143 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4188 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm3998 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4077 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4126 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4107 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4181 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4147 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4167 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4138 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4142 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4011 : R.eq 6 14 = false := hm2_of hnomono 0 4 5 rfl
  have hm4041 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4070 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4071 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4090 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4125 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4042 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4046 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4161 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4196 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4013 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4020 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4120 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4128 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4180 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hr4065 : R.eq 7 4 = false → R.eq 7 5 = false → R.eq 7 17 = false → R.eq 4 5 = false → R.eq 4 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 4 1 3 2 6 rfl
  have hr4074 : R.eq 9 8 = false → R.eq 9 17 = false → R.eq 9 20 = false → R.eq 8 17 = false → R.eq 8 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 3 4 2 6 5 rfl
  have hr4100 : R.eq 9 14 = false → R.eq 9 12 = false → R.eq 9 1 = false → R.eq 14 12 = false → R.eq 14 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 3 4 5 2 0 rfl
  have hr4114 : R.eq 5 2 = false → R.eq 5 0 = false → R.eq 5 6 = false → R.eq 2 0 = false → R.eq 2 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 3 2 1 0 4 rfl
  have hr4129 : R.eq 20 11 = false → R.eq 20 4 = false → R.eq 20 3 = false → R.eq 11 4 = false → R.eq 11 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 6 5 1 3 0 rfl
  have hr4130 : R.eq 17 20 = false → R.eq 17 13 = false → R.eq 17 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 2 6 5 3 4 rfl
  have hr4166 : R.eq 18 9 = false → R.eq 18 14 = false → R.eq 18 11 = false → R.eq 9 14 = false → R.eq 9 11 = false → R.eq 14 11 = false → False := hr4_of hnorain 6 3 4 5 1 rfl
  have hr4183 : R.eq 12 17 = false → R.eq 12 18 = false → R.eq 12 9 = false → R.eq 17 18 = false → R.eq 17 9 = false → R.eq 18 9 = false → False := hr4_of hnorain 5 2 6 3 4 rfl
  have hr3996 : R.eq 9 14 = false → R.eq 9 12 = false → R.eq 9 17 = false → R.eq 14 12 = false → R.eq 14 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 3 4 5 2 6 rfl
  have hr4054 : R.eq 6 8 = false → R.eq 6 17 = false → R.eq 6 20 = false → R.eq 8 17 = false → R.eq 8 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 0 4 2 6 5 rfl
  have hr4044 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 6 = false → R.eq 12 1 = false → R.eq 12 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 6 5 2 0 4 rfl
  have hr3994 : R.eq 17 18 = false → R.eq 17 9 = false → R.eq 17 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 2 6 3 4 5 rfl
  have hr4068 : R.eq 12 17 = false → R.eq 12 18 = false → R.eq 12 3 = false → R.eq 17 18 = false → R.eq 17 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 2 6 3 0 rfl
  have hr4017 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 17 = false → R.eq 13 5 = false → R.eq 13 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 4 5 3 2 6 rfl
  have hr4005 : R.eq 9 14 = false → R.eq 9 12 = false → R.eq 9 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 3 4 5 2 1 rfl
  have c4225 : R.eq 4 17 = false → R.eq 5 7 = false → R.eq 7 17 = false → False := fun a0 a1 a2 => let u0 := hm4037; let u1 := hm4058; let u2 := hm4110; hr4065 (R.symmF u1) (R.symmF a1) a2 u2 a0 u0
  have c4231 : R.eq 8 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4127; let u2 := hm4186; hr4074 (R.symmF u0) a1 a2 u1 a0 u2
  have c4250 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4089; let u1 := hm4109; let u2 := hm4165; hr4100 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4258 : R.eq 0 5 = false → R.eq 2 6 = false → R.eq 5 6 = false → False := fun a0 a1 a2 => let u0 := hm4093; let u1 := hm4143; let u2 := hm4188; hr4114 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4267 : R.eq 3 11 = false → R.eq 3 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4077; let u2 := hm4126; hr4129 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4268 : R.eq 9 17 = false → R.eq 13 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4107; let u1 := hm4181; let u2 := hm4186; hr4130 u2 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c4294 : R.eq 9 11 = false → R.eq 11 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4089; let u1 := hm4147; let u2 := hm4167; hr4166 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c4308 : R.eq 9 12 = false → R.eq 12 18 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4138; let u1 := hm4142; let u2 := hm4167; hr4183 u1 a1 (R.symmF a0) u0 (R.symmF a2) (R.symmF u2)
  have c4329 : R.eq 9 20 = true → False := fun a0 => let u0 := hm4011; let u1 := hm4034; let u2 := hm4041; let u3 := hm4070; let u4 := hm4071; let u5 := hm4077; let u6 := hm4089; let u7 := hm4090; let u8 := hm4109; let u9 := hm4125; let u10 := hm4127; let u11 := hm4142; let u12 := hm4167; let u13 := hm4186; let u14 := R.transF2 (R.symm 9 20 a0) (R.symmF u13); let u15 := R.transF2 (R.symm 9 20 a0) (R.symmF u7); let u16 := R.transF1 (R.symm 9 20 a0) u3; let u17 := R.transF2 (R.symm 9 20 a0) (R.symmF u5); let u18 := R.transF1 (R.symm 9 20 a0) u1; let u19 := r4_4 hr3996 u6 u15 u14 (R.symmF u8) u11; let u20 := of_f (fun u_h => c4308 u15 u_h u14); let u21 := R.transF1 (R.symm 12 18 u20) (R.symmF u8); let u22 := of_f (fun u_h => c4294 u17 u_h u21); let u23 := R.transF1 (R.symm 14 17 u19) u0; let u24 := R.transF1 u22 u4; let u25 := r4_2 hr4054 u9 u23 u10 u18 u13; let u26 := of_f (fun u_h => c4267 u24 u_h u16); R.transC u26 (R.symm 6 20 u25) u2
  have c4330 : R.eq 9 17 = false → False := fun a0 => let u0 := hm4041; let u1 := hm4042; let u2 := hm4046; let u3 := hm4071; let u4 := hm4089; let u5 := hm4090; let u6 := hm4109; let u7 := hm4125; let u8 := hm4127; let u9 := hm4138; let u10 := hm4142; let u11 := hm4161; let u12 := hm4165; let u13 := hm4167; let u14 := hm4181; let u15 := hm4186; let u16 := hm4196; let u17 := of_t (fun u_h => c4329 u_h); let u18 := of_f (fun u_h => c4231 u_h a0 u17); let u19 := of_f (fun u_h => c4268 a0 u_h u17); let u20 := R.transF1 (R.symm 8 20 u18) u1; let u21 := R.transF1 (R.symm 8 20 u18) u7; let u22 := R.transF1 (R.symm 13 17 u19) u11; let u23 := R.transF1 (R.symm 13 17 u19) (R.symmF u16); let u24 := R.symm 12 6 (r4_4 hr4044 (R.symmF u5) (R.symmF u20) (R.symmF u21) (R.symmF u12) u2); let u25 := R.symm 18 14 (r4_4 hr3994 u9 (R.symmF a0) (R.symmF u23) (R.symmF u13) u4); let u26 := R.transF1 (R.symm 6 12 u24) u0; let u27 := R.transF1 (R.symm 14 18 u25) u6; hr4068 u10 u27 (R.symmF u26) u9 (R.symmF u22) (R.symmF u3)
  exact let u0 := hm4011; let u1 := hm4013; let u2 := hm4020; let u3 := hm4037; let u4 := hm4046; let u5 := hm4070; let u6 := hm4089; let u7 := hm4107; let u8 := hm4109; let u9 := hm4110; let u10 := hm4120; let u11 := hm4128; let u12 := hm4142; let u13 := hm4143; let u14 := hm4165; let u15 := hm4180; let u16 := hm4188; let u17 := hm4196; let u18 := of_f (fun u_h => c4330 u_h); let u19 := R.transF1 (R.symm 9 17 u18) (R.symmF u6); let u20 := R.transF1 (R.symm 9 17 u18) (R.symmF u7); let u21 := R.transF2 (R.symm 9 17 u18) (R.symmF u12); let u22 := R.transF1 (R.symm 9 17 u18) u5; let u23 := R.transF1 (R.symm 9 17 u18) u10; let u24 := R.symm 14 5 (r4_1 hr4017 (R.symmF u17) u19 (R.symmF u2) u20 u3); let u25 := of_f (fun u_h => c4225 u22 u_h u23); let u26 := R.transF1 (R.symm 5 14 u24) u15; let u27 := R.transF2 (R.symm 5 14 u24) (R.symmF u0); let u28 := R.transF1 (R.symm 5 14 u24) u13; let u29 := R.transF1 u25 u1; let u30 := of_f (fun u_h => c4250 u_h u26 u21); let u31 := R.symm 9 2 (r4_2 hr4005 u6 u21 (R.symmF u8) (R.symmF u28) (R.symmF u11)); let u32 := of_f (fun u_h => c4258 u29 u_h u27); let u33 := R.transF1 (R.symm 1 9 u30) (R.symmF u4); R.transC (R.symm 2 6 u32) u31 u33

theorem bad24_56 : ¬ PathGood 2 4 (codeToTourney 7 148053) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 148053 c
  have hm4042 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4139 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4144 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4039 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4060 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4123 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4077 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4160 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4034 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4212 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4025 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4135 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4163 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4096 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4121 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm4192 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4116 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4208 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm3998 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4010 : R.eq 6 14 = false := hm2_of hnomono 0 4 5 rfl
  have hm4074 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4085 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4097 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4141 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4168 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4181 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4225 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4045 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4049 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4194 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm3999 : R.eq 15 17 = false := R.symmF (hm2_of hnomono 2 6 0 rfl)
  have hm4018 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4037 : R.eq 2 17 = false := hm2_of hnomono 1 2 6 rfl
  have hm4106 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4126 : R.eq 6 15 = false := R.symmF (hm2_of hnomono 6 0 4 rfl)
  have hm4133 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4142 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4169 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4176 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4178 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4200 : R.eq 0 15 = false := R.symmF (hm2_of hnomono 6 0 1 rfl)
  have hm4207 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hr4054 : R.eq 3 6 = false → R.eq 3 8 = false → R.eq 3 17 = false → R.eq 6 8 = false → R.eq 6 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 3 0 4 2 6 rfl
  have hr4068 : R.eq 7 4 = false → R.eq 7 5 = false → R.eq 7 17 = false → R.eq 4 5 = false → R.eq 4 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 4 1 3 2 6 rfl
  have hr4072 : R.eq 17 18 = false → R.eq 17 3 = false → R.eq 17 6 = false → R.eq 18 3 = false → R.eq 18 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 2 6 3 0 4 rfl
  have hr4081 : R.eq 9 8 = false → R.eq 9 17 = false → R.eq 9 20 = false → R.eq 8 17 = false → R.eq 8 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 3 4 2 6 5 rfl
  have hr4092 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 2 6 4 1 rfl
  have hr4109 : R.eq 9 14 = false → R.eq 9 12 = false → R.eq 9 1 = false → R.eq 14 12 = false → R.eq 14 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 3 4 5 2 0 rfl
  have hr4149 : R.eq 17 20 = false → R.eq 17 13 = false → R.eq 17 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 2 6 5 3 4 rfl
  have hr4170 : R.eq 17 19 = false → R.eq 17 7 = false → R.eq 17 4 = false → R.eq 19 7 = false → R.eq 19 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 2 6 4 1 3 rfl
  have hr4196 : R.eq 8 17 = false → R.eq 8 20 = false → R.eq 8 13 = false → R.eq 17 20 = false → R.eq 17 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 4 2 6 5 3 rfl
  have hr3997 : R.eq 9 14 = false → R.eq 9 12 = false → R.eq 9 17 = false → R.eq 14 12 = false → R.eq 14 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 3 4 5 2 6 rfl
  have hr3992 : R.eq 17 20 = false → R.eq 17 11 = false → R.eq 17 4 = false → R.eq 20 11 = false → R.eq 20 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 2 6 5 1 3 rfl
  have hr4047 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 6 = false → R.eq 12 1 = false → R.eq 12 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 6 5 2 0 4 rfl
  have hr3994 : R.eq 17 18 = false → R.eq 17 9 = false → R.eq 17 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 2 6 3 4 5 rfl
  have hr4055 : R.eq 17 19 = false → R.eq 17 14 = false → R.eq 17 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 2 6 4 5 3 rfl
  have hr4015 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 17 = false → R.eq 13 5 = false → R.eq 13 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 4 5 3 2 6 rfl
  have hr4044 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 5 3 4 1 2 rfl
  have hr4024 : R.eq 12 1 = false → R.eq 12 6 = false → R.eq 12 7 = false → R.eq 1 6 = false → R.eq 1 7 = false → R.eq 6 7 = false → False := hr4_of hnorain 5 2 0 4 1 rfl
  have hr4063 : R.eq 15 0 = false → R.eq 15 4 = false → R.eq 15 9 = false → R.eq 0 4 = false → R.eq 0 9 = false → R.eq 4 9 = false → False := hr4_of hnorain 6 0 1 3 4 rfl
  have c4244 : R.eq 3 8 = false → R.eq 3 17 = false → R.eq 6 17 = false → False := fun a0 a1 a2 => let u0 := hm4042; let u1 := hm4139; let u2 := hm4144; hr4054 u0 a0 a1 u1 a2 u2
  have c4251 : R.eq 4 17 = false → R.eq 5 7 = false → R.eq 7 17 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4060; let u2 := hm4123; hr4068 (R.symmF u1) (R.symmF a1) a2 u2 a0 u0
  have c4254 : R.eq 3 17 = false → R.eq 6 17 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4042; let u1 := hm4077; let u2 := hm4160; hr4072 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c4260 : R.eq 8 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4144; let u2 := hm4212; hr4081 (R.symmF u0) a1 a2 u1 a0 u2
  have c4270 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4135; let u2 := hm4163; hr4092 u2 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u0)
  have c4281 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4096; let u1 := hm4121; let u2 := hm4192; hr4109 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4307 : R.eq 9 17 = false → R.eq 13 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4116; let u1 := hm4208; let u2 := hm4212; hr4149 u2 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c4324 : R.eq 4 17 = false → R.eq 4 19 = false → R.eq 7 17 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4060; let u2 := hm4135; hr4170 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4343 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4144; let u1 := hm4208; let u2 := hm4212; hr4196 u0 a1 a0 u2 (R.symmF a2) (R.symmF u1)
  have c4374 : R.eq 9 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4010; let u2 := hm4034; let u3 := hm4074; let u4 := hm4085; let u5 := hm4096; let u6 := hm4097; let u7 := hm4121; let u8 := hm4139; let u9 := hm4141; let u10 := hm4144; let u11 := hm4163; let u12 := hm4168; let u13 := hm4181; let u14 := hm4208; let u15 := hm4212; let u16 := hm4225; let u17 := R.transF2 (R.symm 9 20 a0) (R.symmF u15); let u18 := R.transF2 (R.symm 9 20 a0) (R.symmF u6); let u19 := R.transF1 (R.symm 9 20 a0) u3; let u20 := R.transF1 (R.symm 9 20 a0) u2; let u21 := r4_4 hr3997 u5 u18 u17 (R.symmF u7) u11; let u22 := R.transF1 (R.symm 14 17 u21) u16; let u23 := of_f (fun u_h => c4343 u_h u20 u22); let u24 := R.transF1 (R.symm 14 17 u21) u1; let u25 := R.transF1 (R.symm 14 17 u21) u12; let u26 := R.transF1 u23 u13; let u27 := R.symm 17 4 (r4_2 hr3992 u15 (R.symmF u25) (R.symmF u4) (R.symmF u19) (R.symmF u9)); let u28 := of_f (fun u_h => c4244 u26 u_h u24); R.transC u28 (R.symm 4 17 u27) u0
  have c4375 : R.eq 9 17 = false → False := fun a0 => let u0 := hm4010; let u1 := hm4045; let u2 := hm4049; let u3 := hm4077; let u4 := hm4096; let u5 := hm4097; let u6 := hm4139; let u7 := hm4144; let u8 := hm4160; let u9 := hm4163; let u10 := hm4181; let u11 := hm4192; let u12 := hm4194; let u13 := hm4208; let u14 := hm4212; let u15 := hm4225; let u16 := of_t (fun u_h => c4374 u_h); let u17 := of_f (fun u_h => c4260 u_h a0 u16); let u18 := of_f (fun u_h => c4307 a0 u_h u16); let u19 := R.transF1 (R.symm 8 20 u17) u1; let u20 := R.transF1 (R.symm 8 20 u17) u6; let u21 := R.transF1 (R.symm 13 17 u18) u10; let u22 := R.transF1 (R.symm 13 17 u18) (R.symmF u15); let u23 := R.symm 12 6 (r4_4 hr4047 (R.symmF u5) (R.symmF u19) (R.symmF u20) (R.symmF u11) u2); let u24 := R.symm 18 14 (r4_4 hr3994 u8 (R.symmF a0) (R.symmF u22) (R.symmF u12) u4); let u25 := R.transF2 (R.symm 6 12 u23) u9; let u26 := R.transF1 (R.symm 14 18 u24) u0; c4254 u21 u25 u26
  exact let u0 := hm3999; let u1 := hm4018; let u2 := hm4025; let u3 := hm4037; let u4 := hm4039; let u5 := hm4049; let u6 := hm4074; let u7 := hm4096; let u8 := hm4106; let u9 := hm4116; let u10 := hm4121; let u11 := hm4123; let u12 := hm4126; let u13 := hm4133; let u14 := hm4135; let u15 := hm4142; let u16 := hm4163; let u17 := hm4169; let u18 := hm4176; let u19 := hm4178; let u20 := hm4192; let u21 := hm4200; let u22 := hm4207; let u23 := hm4225; let u24 := of_f (fun u_h => c4375 u_h); let u25 := R.transF1 (R.symm 9 17 u24) (R.symmF u7); let u26 := R.transF1 (R.symm 9 17 u24) (R.symmF u9); let u27 := R.transF2 (R.symm 9 17 u24) (R.symmF u0); let u28 := R.transF1 u24 u3; let u29 := R.transF1 (R.symm 9 17 u24) u6; let u30 := R.transF1 (R.symm 9 17 u24) u13; let u31 := R.transF2 (R.symm 9 17 u24) (R.symmF u16); let u32 := R.symm 19 13 (r4_4 hr4055 u14 (R.symmF u25) (R.symmF u26) (R.symmF u17) (R.symmF u23)); let u33 := R.symm 14 5 (r4_1 hr4015 (R.symmF u23) u25 (R.symmF u1) u26 u4); let u34 := of_f (fun u_h => c4251 u29 u_h u30); let u35 := of_f (fun u_h => c4324 u29 u_h u30); let u36 := R.transF1 u32 u2; let u37 := R.transF1 (R.symm 5 14 u33) u22; let u38 := R.transF2 (R.symm 5 14 u33) (R.symmF u10); let u39 := R.transF1 (R.symm 5 7 u34) u22; let u40 := R.transF2 u34 u38; let u41 := R.trans 4 19 13 u35 (R.symm 13 19 u32); let u42 := R.symm 13 2 (r4_2 hr4044 (R.symmF u9) (R.symmF u36) (R.symmF u13) (R.symmF u28) (R.symmF u8)); let u43 := of_f (fun u_h => c4281 u_h u37 u31); let u44 := R.symm 12 6 (r4_1 hr4024 (R.symmF u20) (R.symmF u40) u5 u39 u19); let u45 := of_f (fun u_h => c4270 u40 u30 u_h); let u46 := R.trans 2 13 19 u42 u32; let u47 := R.trans 2 13 4 u42 (R.symm 4 13 u41); let u48 := R.transF1 (R.symm 1 9 u43) u15; let u49 := R.transF2 u44 u12; let u50 := R.transF1 (R.symm 12 19 u45) (R.symmF u49); let u51 := R.transF2 (R.symm 2 19 u46) (R.symmF u50); let u52 := R.transF2 u47 u51; hr4063 (R.symmF u21) (R.symmF u52) (R.symmF u27) u18 u48 u6

theorem bad24_57 : ¬ PathGood 2 4 (codeToTourney 7 148109) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 148109 c
  have hm4017 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4115 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4200 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4040 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4163 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4205 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4035 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4114 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4150 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4032 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4097 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4116 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4045 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4049 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4136 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4201 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4206 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4038 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4120 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4011 : R.eq 0 7 = false := hm2_of hnomono 0 1 4 rfl
  have hm4018 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4139 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4152 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4006 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4106 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4137 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4022 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4076 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4088 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm4219 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4087 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4164 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4183 : R.eq 7 14 = false := hm2_of hnomono 1 4 5 rfl
  have hm4083 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4185 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4191 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4210 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hr4025 : R.eq 13 5 = false → R.eq 13 1 = false → R.eq 13 0 = false → R.eq 5 1 = false → R.eq 5 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 3 2 0 1 rfl
  have hr4042 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 3 = false → R.eq 8 1 = false → R.eq 8 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 6 4 2 0 3 rfl
  have hr4046 : R.eq 5 17 = false → R.eq 5 19 = false → R.eq 5 14 = false → R.eq 17 19 = false → R.eq 17 14 = false → R.eq 19 14 = false → False := hr4_of hnorain 3 2 6 4 5 rfl
  have hr4082 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 17 = false → R.eq 9 8 = false → R.eq 9 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 5 3 4 2 6 rfl
  have hr4118 : R.eq 17 18 = false → R.eq 17 4 = false → R.eq 17 7 = false → R.eq 18 4 = false → R.eq 18 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 2 6 3 1 4 rfl
  have hr4124 : R.eq 17 20 = false → R.eq 17 13 = false → R.eq 17 9 = false → R.eq 20 13 = false → R.eq 20 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 2 6 5 3 4 rfl
  have hr4142 : R.eq 6 3 = false → R.eq 6 5 = false → R.eq 6 17 = false → R.eq 3 5 = false → R.eq 3 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 4 0 3 2 6 rfl
  have hr4143 : R.eq 5 1 = false → R.eq 5 0 = false → R.eq 5 7 = false → R.eq 1 0 = false → R.eq 1 7 = false → R.eq 0 7 = false → False := hr4_of hnorain 3 2 0 1 4 rfl
  have hr4148 : R.eq 13 4 = false → R.eq 13 2 = false → R.eq 13 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 5 3 1 2 0 rfl
  have hr4153 : R.eq 17 20 = false → R.eq 17 10 = false → R.eq 17 3 = false → R.eq 20 10 = false → R.eq 20 3 = false → R.eq 10 3 = false → False := hr4_of hnorain 2 6 5 0 3 rfl
  have hr4158 : R.eq 13 5 = false → R.eq 13 17 = false → R.eq 13 19 = false → R.eq 5 17 = false → R.eq 5 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 5 3 2 6 4 rfl
  have hr4189 : R.eq 3 5 = false → R.eq 3 17 = false → R.eq 3 19 = false → R.eq 5 17 = false → R.eq 5 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 0 3 2 6 4 rfl
  have hr4015 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 17 = false → R.eq 13 5 = false → R.eq 13 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 4 5 3 2 6 rfl
  have hr3993 : R.eq 17 18 = false → R.eq 17 9 = false → R.eq 17 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 2 6 3 4 5 rfl
  have hr4043 : R.eq 17 19 = false → R.eq 17 14 = false → R.eq 17 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 2 6 4 5 3 rfl
  have c4229 : R.eq 0 5 = false → R.eq 0 13 = false → R.eq 1 13 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4115; let u2 := hm4200; hr4025 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4235 : R.eq 1 19 = false → R.eq 3 8 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4040; let u1 := hm4163; let u2 := hm4205; hr4042 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4237 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4114; let u2 := hm4150; hr4046 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c4259 : R.eq 8 13 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4097; let u2 := hm4116; hr4082 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4284 : R.eq 4 17 = false → R.eq 7 17 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4045; let u1 := hm4049; let u2 := hm4136; hr4118 u2 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u1
  have c4289 : R.eq 9 17 = false → R.eq 13 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4097; let u1 := hm4201; let u2 := hm4206; hr4124 u2 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c4303 : R.eq 3 17 = false → R.eq 5 6 = false → R.eq 6 17 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4038; let u2 := hm4120; hr4142 (R.symmF u1) (R.symmF a1) a2 u2 a0 u0
  have c4304 : R.eq 0 5 = false → R.eq 1 7 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4115; let u2 := hm4200; hr4143 (R.symmF u2) (R.symmF a0) a2 (R.symmF u1) a1 u0
  have c4309 : R.eq 1 4 = false → R.eq 1 13 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4139; let u2 := hm4152; hr4148 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4311 : R.eq 3 17 = false → R.eq 3 20 = false → R.eq 10 17 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4106; let u2 := hm4206; hr4153 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4316 : R.eq 5 19 = false → R.eq 13 17 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4035; let u2 := hm4114; hr4158 (R.symmF u0) a1 a2 u1 a0 u2
  have c4341 : R.eq 3 17 = false → R.eq 3 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4114; let u2 := hm4120; hr4189 u2 a0 a1 u0 a2 u1
  have c4366 : R.eq 3 17 = false → R.eq 3 19 = false → R.eq 6 17 = false → False := fun a0 a1 a2 => let u0 := hm4137; let u1 := of_f (fun u_h => c4303 a0 u_h a2); let u2 := R.transF2 (R.symm 5 6 u1) u0; c4341 a0 a1 u2
  have c4373 : R.eq 14 17 = true → False := fun a0 => let u0 := hm4022; let u1 := hm4076; let u2 := hm4088; let u3 := hm4097; let u4 := hm4116; let u5 := hm4120; let u6 := hm4163; let u7 := hm4200; let u8 := hm4201; let u9 := hm4205; let u10 := hm4206; let u11 := hm4219; let u12 := R.transF1 (R.symm 14 17 a0) u11; let u13 := R.transF1 (R.symm 14 17 a0) u0; let u14 := R.transF1 (R.symm 14 17 a0) u1; let u15 := of_f (fun u_h => c4259 u_h u14 u12); let u16 := of_f (fun u_h => c4289 u14 u12 u_h); let u17 := R.transF2 u15 u6; let u18 := R.transF1 (R.symm 9 20 u16) u2; let u19 := of_f (fun u_h => c4316 u_h u12 u17); let u20 := R.transF1 (R.symm 5 19 u19) u7; let u21 := R.transF1 (R.symm 5 19 u19) u5; let u22 := of_f (fun u_h => c4235 u20 u_h u21); let u23 := R.transF2 (R.symm 3 8 u22) u4; c4311 u23 u18 u13
  have c4374 : R.eq 14 18 = true → False := fun a0 => let u0 := hm4017; let u1 := hm4035; let u2 := hm4087; let u3 := hm4114; let u4 := hm4116; let u5 := hm4120; let u6 := hm4136; let u7 := hm4137; let u8 := hm4139; let u9 := hm4150; let u10 := hm4163; let u11 := hm4164; let u12 := hm4183; let u13 := hm4200; let u14 := hm4205; let u15 := hm4219; let u16 := of_t (fun u_h => c4373 u_h); let u17 := R.transF1 a0 u2; let u18 := R.transF1 (R.symm 14 18 a0) u12; let u19 := of_f (fun u_h => c4237 u17 u_h u16); let u20 := r4_4 hr4015 (R.symmF u15) (R.symmF u17) u16 (R.symmF u0) u1; let u21 := R.transF1 (R.symm 5 19 u19) u13; let u22 := R.transF1 (R.symm 5 19 u19) u5; let u23 := R.transF2 (R.symm 5 19 u19) (R.symmF u7); let u24 := R.transF1 (R.symm 13 17 u20) u8; let u25 := of_f (fun u_h => c4235 u21 u_h u22); let u26 := of_f (fun u_h => c4284 u24 u_h u18); let u27 := R.transF2 (R.symm 3 8 u25) u4; let u28 := of_f (fun u_h => c4303 u27 u23 u_h); R.transC u28 (R.symm 7 17 u26) u11
  exact let u0 := hm4049; let u1 := hm4076; let u2 := hm4083; let u3 := hm4088; let u4 := hm4097; let u5 := hm4114; let u6 := hm4115; let u7 := hm4136; let u8 := hm4150; let u9 := hm4152; let u10 := hm4164; let u11 := hm4185; let u12 := hm4191; let u13 := hm4200; let u14 := hm4205; let u15 := hm4210; let u16 := hm4219; let u17 := of_t (fun u_h => c4373 u_h); let u18 := of_t (fun u_h => c4374 u_h); let u19 := R.symm 17 9 (r4_1 hr3993 u7 (R.symmF u17) (R.symmF u11) (R.symmF u18) u1); let u20 := R.transF1 (R.symm 9 17 u19) u3; let u21 := R.transF1 (R.symm 9 17 u19) u12; let u22 := R.transF1 (R.symm 9 17 u19) (R.symmF u4); let u23 := of_f (fun u_h => c4303 u20 u_h u21); let u24 := of_f (fun u_h => c4366 u20 u_h u21); let u25 := R.symm 19 13 (r4_4 hr4043 u5 (R.symmF u17) (R.symmF u22) (R.symmF u8) (R.symmF u16)); let u26 := R.transF1 u23 u15; let u27 := R.transF2 (R.symm 5 6 u23) u10; let u28 := R.transF1 (R.symm 3 19 u24) u14; let u29 := R.transF1 u25 u28; let u30 := of_f (fun u_h => c4229 u26 u_h u29); let u31 := of_f (fun u_h => c4304 u26 u_h u27); let u32 := R.transF1 (R.symm 0 13 u30) (R.symmF u2); let u33 := R.transF2 (R.symm 1 7 u31) (R.symmF u0); c4309 u33 u29 u32

theorem bad24_58 : ¬ PathGood 2 4 (codeToTourney 7 524290) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524290 c
  have hm3996 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4040 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4063 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm3995 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4008 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4057 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4021 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4033 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4051 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm3992 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4014 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4025 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4015 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4019 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4049 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4023 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4041 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4047 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4017 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4055 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4074 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4026 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4061 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4011 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4048 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4067 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4027 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4024 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm3998 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4016 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4058 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4059 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4068 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hr4004 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 1 = false → R.eq 7 0 = false → R.eq 7 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 4 1 0 2 rfl
  have hr4006 : R.eq 14 6 = false → R.eq 14 1 = false → R.eq 14 2 = false → R.eq 6 1 = false → R.eq 6 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 5 4 0 2 1 rfl
  have hr4028 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 4 3 2 1 rfl
  have hr4030 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr4031 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4035 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 5 1 0 2 rfl
  have hr4038 : R.eq 19 20 = false → R.eq 19 12 = false → R.eq 19 2 = false → R.eq 20 12 = false → R.eq 20 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 4 6 5 2 1 rfl
  have hr4039 : R.eq 14 19 = false → R.eq 14 16 = false → R.eq 14 0 = false → R.eq 19 16 = false → R.eq 19 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 5 4 6 1 0 rfl
  have hr4043 : R.eq 19 18 = false → R.eq 19 5 = false → R.eq 19 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 6 3 2 1 rfl
  have hr4050 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4052 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 5 4 0 2 rfl
  have hr4054 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4060 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4062 : R.eq 19 16 = false → R.eq 19 0 = false → R.eq 19 1 = false → R.eq 16 0 = false → R.eq 16 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 4 6 1 0 2 rfl
  have hr4069 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4070 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr4073 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 5 4 1 0 rfl
  have hr4002 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have hr4013 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4010 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 4 2 1 0 rfl
  have hr3997 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 6 5 3 0 rfl
  have hr3994 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4012 : R.eq 19 20 = false → R.eq 19 11 = false → R.eq 19 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 4 6 5 1 0 rfl
  have hr3999 : R.eq 19 18 = false → R.eq 19 4 = false → R.eq 19 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 6 3 1 0 rfl
  have hr4001 : R.eq 19 18 = false → R.eq 19 3 = false → R.eq 19 1 = false → R.eq 18 3 = false → R.eq 18 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 4 6 3 0 2 rfl
  have c4075 : R.eq 0 14 = false → R.eq 1 7 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4040; let u2 := hm4063; hr4004 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4076 : R.eq 1 14 = false → R.eq 2 6 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4008; let u2 := hm4057; hr4006 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4080 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4033; let u2 := hm4051; hr4028 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4082 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm4014; let u2 := hm4025; hr4030 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4083 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm4015; let u2 := hm4021; hr4031 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4085 : R.eq 0 20 = false → R.eq 1 11 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4040; let u2 := hm4049; hr4035 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4087 : R.eq 2 19 = false → R.eq 2 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4041; let u2 := hm4047; hr4038 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4088 : R.eq 0 14 = false → R.eq 0 19 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4055; let u2 := hm4074; hr4039 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4090 : R.eq 2 18 = false → R.eq 2 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4026; let u1 := hm4051; let u2 := hm4061; hr4043 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4094 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm4021; let u2 := hm4033; hr4050 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4095 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm3995; let u2 := hm4008; hr4052 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4097 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4055; let u2 := hm4061; hr4054 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4099 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4048; let u2 := hm4067; hr4060 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4100 : R.eq 0 19 = false → R.eq 1 16 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4040; let u2 := hm4074; hr4062 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4103 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm4021; let u2 := hm4027; hr4069 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4104 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4024; let u2 := hm4041; hr4070 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4107 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm3996; let u2 := hm4063; hr4073 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4109 : R.eq 8 20 = true → R.eq 1 8 = false → R.eq 1 14 = false → R.eq 6 8 = false → False := fun a0 a1 a2 a3 => let u0 := R.transF1 (R.symm 8 20 a0) a3; let u1 := R.transF1 (R.symm 8 20 a0) a1; c4095 a2 u1 u0
  have c4110 : R.eq 13 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4008; let u2 := hm4014; let u3 := hm4016; let u4 := hm4024; let u5 := hm4025; let u6 := hm4026; let u7 := hm4040; let u8 := hm4048; let u9 := hm4051; let u10 := hm4055; let u11 := hm4057; let u12 := hm4058; let u13 := hm4059; let u14 := hm4061; let u15 := hm4063; let u16 := hm4068; let u17 := R.transF1 (R.symm 13 19 a0) u13; let u18 := R.transF1 (R.symm 13 19 a0) u8; let u19 := R.transF1 (R.symm 13 19 a0) u0; let u20 := R.symm 14 5 (r4_2 hr4002 u10 a1 (R.symmF u14) (R.symmF u19) (R.symmF u6)); let u21 := R.symm 14 3 (r4_2 hr4013 u10 a1 (R.symmF u14) (R.symmF u17) (R.symmF u3)); let u22 := R.transF1 (R.symm 3 14 u21) u16; let u23 := of_f (fun u_h => c4097 u_h u18 a1); let u24 := R.transF1 (R.symm 5 14 u20) u9; let u25 := of_f (fun u_h => c4076 u22 u_h u24); let u26 := R.transF1 (R.symm 4 14 u23) u12; let u27 := of_f (fun u_h => c4075 u26 u_h u22); let u28 := R.symm 8 0 (r4_4 hr4010 (R.symmF u5) (R.symmF u24) (R.symmF u26) (R.symmF u2) (R.symmF u4)); let u29 := R.transF2 u25 u2; let u30 := R.transF1 (R.symm 0 8 u28) (R.symmF u7); let u31 := of_t (fun u_h => c4109 u_h u30 u22 u29); let u32 := of_f (fun u_h => c4082 u24 u_h u31); let u33 := R.transF1 (R.symm 2 20 u32) u4; let u34 := R.transF1 (R.symm 2 20 u32) u11; let u35 := of_f (fun u_h => c4107 u26 u33 u_h); R.transC u27 u35 u34
  have c4111 : R.eq 1 14 = false → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3992; let u1 := hm3998; let u2 := hm4011; let u3 := hm4016; let u4 := hm4019; let u5 := hm4026; let u6 := hm4040; let u7 := hm4041; let u8 := hm4047; let u9 := hm4049; let u10 := hm4051; let u11 := hm4055; let u12 := hm4057; let u13 := hm4058; let u14 := hm4059; let u15 := hm4067; let u16 := hm4068; let u17 := hm4074; let u18 := R.transF1 (R.symm 18 20 a1) u3; let u19 := R.transF1 a1 u0; let u20 := R.transF1 (R.symm 18 20 a1) u5; let u21 := R.transF1 (R.symm 18 20 a1) u2; let u22 := of_t (fun u_h => c4110 u_h u19); let u23 := R.symm 19 3 (r4_2 hr3997 u8 (R.symmF u22) (R.symmF u15) (R.symmF u18) (R.symmF u14)); let u24 := R.symm 19 5 (r4_2 hr3994 u8 (R.symmF u22) (R.symmF u15) (R.symmF u20) (R.symmF u1)); let u25 := of_f (fun u_h => c4099 u_h u21 u22); let u26 := R.transF1 (R.symm 3 19 u23) u16; let u27 := R.transF1 (R.symm 5 19 u24) u10; let u28 := R.transF1 (R.symm 4 19 u25) u13; let u29 := of_f (fun u_h => c4100 u28 u_h u26); let u30 := R.transF1 (R.symm 1 16 u29) (R.symmF a0); let u31 := of_f (fun u_h => c4088 u_h u28 u30); let u32 := R.transF2 (R.symm 0 14 u31) u0; let u33 := R.symm 19 11 (r4_1 hr4012 u8 (R.symmF u28) (R.symmF u4) (R.symmF u32) (R.symmF u9)); let u34 := R.transF1 u33 u26; let u35 := of_f (fun u_h => c4085 u32 u34 u_h); let u36 := R.transF1 (R.symm 1 20 u35) (R.symmF u12); let u37 := of_f (fun u_h => c4087 u27 u36 u_h); let u38 := of_f (fun u_h => c4104 u_h u32 u36); R.transC u38 u37 u28
  have c4112 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3992; let u1 := hm3998; let u2 := hm4011; let u3 := hm4016; let u4 := hm4019; let u5 := hm4024; let u6 := hm4026; let u7 := hm4033; let u8 := hm4040; let u9 := hm4047; let u10 := hm4049; let u11 := hm4051; let u12 := hm4055; let u13 := hm4057; let u14 := hm4058; let u15 := hm4067; let u16 := hm4068; let u17 := of_f (fun u_h => c4111 u_h a0); let u18 := R.transF1 (R.symm 1 14 u17) (R.symmF u13); let u19 := R.transF1 (R.symm 18 20 a0) u3; let u20 := R.transF1 a0 u0; let u21 := R.transF1 (R.symm 18 20 a0) u6; let u22 := R.transF1 (R.symm 18 20 a0) u2; let u23 := R.transF1 (R.symm 1 14 u17) (R.symmF u16); let u24 := of_f (fun u_h => c4103 u23 u19 u_h); let u25 := R.transF2 (R.symm 1 14 u17) u0; let u26 := R.transF2 (R.symm 1 14 u17) u12; let u27 := of_t (fun u_h => c4110 u_h u20); let u28 := R.symm 19 5 (r4_2 hr3994 u9 (R.symmF u27) (R.symmF u15) (R.symmF u21) (R.symmF u1)); let u29 := of_f (fun u_h => c4099 u_h u22 u27); let u30 := R.transF2 (R.symm 5 19 u28) (R.symmF u12); let u31 := R.transF1 (R.symm 4 19 u29) u14; let u32 := of_f (fun u_h => c4080 u_h u18 u30); let u33 := R.trans 2 9 20 u32 u24; let u34 := R.transF1 (R.symm 2 20 u33) u5; let u35 := R.symm 19 11 (r4_1 hr4012 u9 (R.symmF u31) (R.symmF u4) (R.symmF u34) (R.symmF u10)); let u36 := of_f (fun u_h => c4085 u34 u_h u25); R.transC u36 u35 u26
  have c4113 : R.eq 0 20 = false → R.eq 0 19 = false → R.eq 1 14 = true → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4014; let u2 := hm4019; let u3 := hm4024; let u4 := hm4025; let u5 := hm4027; let u6 := hm4040; let u7 := hm4047; let u8 := hm4049; let u9 := hm4051; let u10 := hm4055; let u11 := hm4057; let u12 := hm4059; let u13 := hm4061; let u14 := hm4067; let u15 := hm4068; let u16 := of_t (fun u_h => c4112 u_h); let u17 := R.symm 19 11 (r4_1 hr4012 u7 (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u8)); let u18 := R.transF1 (R.symm 1 14 a2) u6; let u19 := R.transF1 (R.symm 1 14 a2) (R.symmF u11); let u20 := R.symm 8 0 (r4_4 hr4010 (R.symmF u4) (R.symmF u19) (R.symmF u18) (R.symmF u1) (R.symmF u3)); let u21 := R.transF2 u20 a0; let u22 := of_f (fun u_h => c4082 u19 u_h u21); let u23 := R.transF1 (R.symm 2 20 u22) u11; let u24 := R.transF2 (R.symm 2 20 u22) (R.symmF u7); let u25 := R.transF2 (R.symm 2 20 u22) (R.symmF u16); let u26 := R.transF1 (R.symm 2 20 u22) (R.symmF u9); let u27 := of_f (fun u_h => c4085 a0 u_h u23); let u28 := of_f (fun u_h => c4090 u25 u24 u_h); let u29 := R.trans 1 11 19 u27 u17; let u30 := R.transF2 (R.symm 5 19 u28) (R.symmF u10); let u31 := R.transF1 (R.symm 5 19 u28) (R.symmF u0); let u32 := R.transF1 (R.symm 1 19 u29) (R.symmF u15); let u33 := of_f (fun u_h => c4094 u30 u26 u_h); let u34 := R.symm 20 3 (r4_4 hr3997 u7 (R.symmF u31) (R.symmF u32) (R.symmF u14) (R.symmF u12)); R.transC u34 (R.symm 9 20 u33) u5
  have c4114 : R.eq 0 19 = false → R.eq 1 14 = true → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4011; let u2 := hm4024; let u3 := hm4033; let u4 := hm4047; let u5 := hm4048; let u6 := hm4051; let u7 := hm4055; let u8 := hm4057; let u9 := hm4058; let u10 := hm4061; let u11 := hm4067; let u12 := of_t (fun u_h => c4112 u_h); let u13 := R.transF1 (R.symm 1 14 a1) (R.symmF u8); let u14 := of_f (fun u_h => c4113 u_h a0 a1); let u15 := R.transF2 (R.symm 0 20 u14) (R.symmF u12); let u16 := R.transF1 (R.symm 0 20 u14) (R.symmF u9); let u17 := R.symm 19 4 (r4_1 hr3999 (R.symmF u10) (R.symmF a0) (R.symmF u1) (R.symmF u15) (R.symmF u9)); let u18 := R.transF2 (R.symm 4 19 u17) (R.symmF u7); let u19 := R.transF1 (R.symm 4 19 u17) (R.symmF u5); let u20 := of_f (fun u_h => c4083 u18 u16 u_h); let u21 := R.transF1 (R.symm 9 20 u20) u3; let u22 := R.symm 19 5 (r4_2 hr3994 u4 (R.symmF u19) (R.symmF u11) (R.symmF u21) (R.symmF u0)); let u23 := R.transF2 (R.symm 5 19 u22) (R.symmF u7); let u24 := R.transF1 (R.symm 0 20 u14) (R.symmF u2); let u25 := R.transF1 u20 u24; c4080 u25 u13 u23
  have c4115 : R.eq 1 14 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4014; let u2 := hm4015; let u3 := hm4024; let u4 := hm4025; let u5 := hm4040; let u6 := hm4047; let u7 := hm4051; let u8 := hm4055; let u9 := hm4057; let u10 := hm4058; let u11 := hm4061; let u12 := hm4067; let u13 := of_t (fun u_h => c4112 u_h); let u14 := R.transF1 (R.symm 1 14 a0) u5; let u15 := R.transF1 (R.symm 1 14 a0) (R.symmF u9); let u16 := of_f (fun u_h => c4114 u_h a0); let u17 := R.transF2 (R.symm 0 19 u16) u6; let u18 := R.transF1 (R.symm 0 19 u16) (R.symmF u10); let u19 := R.symm 8 0 (r4_4 hr4010 (R.symmF u4) (R.symmF u15) (R.symmF u14) (R.symmF u1) (R.symmF u3)); let u20 := R.transF1 (R.symm 0 19 u16) (R.symmF u3); let u21 := R.transF2 u19 u17; let u22 := of_f (fun u_h => c4082 u15 u_h u21); let u23 := R.transF2 (R.symm 2 20 u22) (R.symmF u13); let u24 := R.transF1 (R.symm 2 20 u22) (R.symmF u7); let u25 := of_f (fun u_h => c4090 u23 u20 u_h); let u26 := R.transF2 (R.symm 5 19 u25) (R.symmF u8); let u27 := R.transF1 (R.symm 5 19 u25) (R.symmF u0); let u28 := of_f (fun u_h => c4094 u26 u24 u_h); let u29 := of_f (fun u_h => c4099 u18 u_h u27); R.transC u29 (R.symm 9 20 u28) u2
  have c4116 : R.eq 0 19 = true → False := fun a0 => let u0 := hm4015; let u1 := hm4016; let u2 := hm4040; let u3 := hm4047; let u4 := hm4055; let u5 := hm4058; let u6 := hm4059; let u7 := hm4061; let u8 := hm4063; let u9 := hm4067; let u10 := hm4068; let u11 := of_t (fun u_h => c4112 u_h); let u12 := of_t (fun u_h => c4115 u_h); let u13 := R.transF1 (R.symm 0 19 a0) (R.symmF u2); let u14 := R.transF2 (R.symm 0 19 a0) u3; let u15 := R.transF2 (R.symm 0 19 a0) (R.symmF u4); let u16 := R.transF1 (R.symm 0 19 a0) (R.symmF u5); let u17 := of_f (fun u_h => c4107 u15 u14 u_h); let u18 := of_f (fun u_h => c4075 u15 u_h u12); let u19 := R.trans 1 7 20 u18 u17; let u20 := R.transF1 (R.symm 1 20 u19) (R.symmF u10); let u21 := R.transF2 (R.symm 1 20 u19) (R.symmF u11); let u22 := R.symm 19 3 (r4_1 hr4001 (R.symmF u7) (R.symmF u13) (R.symmF u1) (R.symmF u21) (R.symmF u10)); let u23 := R.transF2 (R.symm 3 19 u22) (R.symmF u4); let u24 := R.transF1 (R.symm 3 19 u22) (R.symmF u6); let u25 := of_f (fun u_h => c4103 u23 u20 u_h); let u26 := of_f (fun u_h => c4099 u16 u_h u24); R.transC u26 (R.symm 9 20 u25) u0
  have c4117 : R.eq 1 20 = true → R.eq 0 20 = false → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4016; let u2 := hm4033; let u3 := hm4041; let u4 := hm4047; let u5 := hm4051; let u6 := hm4055; let u7 := hm4057; let u8 := hm4059; let u9 := hm4061; let u10 := hm4067; let u11 := hm4068; let u12 := of_t (fun u_h => c4112 u_h); let u13 := of_t (fun u_h => c4116 u_h); let u14 := R.transF1 (R.symm 1 20 a0) (R.symmF u11); let u15 := R.transF1 (R.symm 1 20 a0) (R.symmF u7); let u16 := of_f (fun u_h => c4104 u_h a1 u15); let u17 := R.transF2 u16 u13; let u18 := of_f (fun u_h => c4087 u_h u15 u17); let u19 := R.transF1 (R.symm 2 19 u18) u7; let u20 := R.transF2 (R.symm 1 20 a0) (R.symmF u12); let u21 := R.transF1 (R.symm 2 19 u18) (R.symmF u5); let u22 := R.symm 19 3 (r4_1 hr4001 (R.symmF u9) (R.symmF u19) (R.symmF u1) (R.symmF u20) (R.symmF u11)); let u23 := R.transF2 (R.symm 3 19 u22) (R.symmF u6); let u24 := R.transF1 (R.symm 3 19 u22) (R.symmF u8); let u25 := of_f (fun u_h => c4103 u23 u14 u_h); let u26 := R.symm 20 5 (r4_4 hr3994 u4 (R.symmF u24) (R.symmF u21) (R.symmF u10) (R.symmF u0)); R.transC u26 (R.symm 9 20 u25) u2
  have c4118 : R.eq 2 20 = false → R.eq 0 20 = false → False := fun a0 a1 => let u0 := hm4019; let u1 := hm4040; let u2 := hm4041; let u3 := hm4047; let u4 := hm4049; let u5 := hm4057; let u6 := of_t (fun u_h => c4116 u_h); let u7 := R.symm 19 11 (r4_1 hr4012 u3 (R.symmF u6) (R.symmF u0) (R.symmF a1) (R.symmF u4)); let u8 := of_t (fun u_h => c4117 u_h a1); let u9 := of_f (fun u_h => c4085 a1 u_h u8); let u10 := R.trans 1 11 19 u9 u7; let u11 := of_f (fun u_h => c4104 u_h a1 a0); let u12 := R.transF1 (R.symm 1 19 u10) (R.symmF u5); let u13 := R.transF2 u11 u6; c4087 u12 a0 u13
  have c4119 : R.eq 0 20 = false → False := fun a0 => let u0 := hm3998; let u1 := hm4019; let u2 := hm4027; let u3 := hm4040; let u4 := hm4047; let u5 := hm4049; let u6 := hm4051; let u7 := hm4055; let u8 := hm4059; let u9 := hm4061; let u10 := hm4067; let u11 := hm4068; let u12 := of_t (fun u_h => c4112 u_h); let u13 := of_t (fun u_h => c4116 u_h); let u14 := of_f (fun u_h => c4118 u_h a0); let u15 := of_t (fun u_h => c4117 u_h a0); let u16 := of_f (fun u_h => c4085 a0 u_h u15); let u17 := R.symm 19 11 (r4_1 hr4012 u4 (R.symmF u13) (R.symmF u1) (R.symmF a0) (R.symmF u5)); let u18 := R.transF2 (R.symm 2 20 u14) (R.symmF u4); let u19 := R.transF2 (R.symm 2 20 u14) (R.symmF u12); let u20 := R.transF1 (R.symm 2 20 u14) (R.symmF u6); let u21 := R.trans 1 11 19 u16 u17; let u22 := R.transF1 (R.symm 1 19 u21) (R.symmF u11); let u23 := of_f (fun u_h => c4090 u19 u18 u_h); let u24 := R.transF2 (R.symm 5 19 u23) (R.symmF u7); let u25 := R.transF1 (R.symm 5 19 u23) (R.symmF u0); let u26 := R.symm 20 3 (r4_4 hr3997 u4 (R.symmF u25) (R.symmF u22) (R.symmF u10) (R.symmF u8)); let u27 := R.transF1 (R.symm 3 20 u26) (R.symmF u2); c4094 u24 u20 u27
  exact let u0 := hm3992; let u1 := hm4011; let u2 := hm4027; let u3 := hm4047; let u4 := hm4048; let u5 := hm4055; let u6 := hm4058; let u7 := hm4059; let u8 := hm4061; let u9 := hm4067; let u10 := hm4068; let u11 := hm4074; let u12 := of_t (fun u_h => c4112 u_h); let u13 := of_t (fun u_h => c4115 u_h); let u14 := of_t (fun u_h => c4116 u_h); let u15 := of_f (fun u_h => c4119 u_h); let u16 := R.transF2 (R.symm 0 20 u15) (R.symmF u0); let u17 := R.transF2 (R.symm 0 20 u15) (R.symmF u12); let u18 := R.transF1 (R.symm 0 20 u15) (R.symmF u6); let u19 := of_f (fun u_h => c4088 u16 u14 u_h); let u20 := R.symm 19 4 (r4_1 hr3999 (R.symmF u8) (R.symmF u14) (R.symmF u1) (R.symmF u17) (R.symmF u6)); let u21 := R.transF1 (R.symm 14 16 u19) u13; let u22 := R.transF2 (R.symm 4 19 u20) (R.symmF u5); let u23 := R.transF1 (R.symm 4 19 u20) (R.symmF u4); let u24 := of_f (fun u_h => c4100 u14 u21 u_h); let u25 := of_f (fun u_h => c4083 u22 u18 u_h); let u26 := R.transF1 (R.symm 1 19 u24) (R.symmF u10); let u27 := R.transF1 (R.symm 9 20 u25) u2; hr3997 u3 (R.symmF u23) (R.symmF u26) (R.symmF u9) (R.symmF u27) (R.symmF u7)

theorem bad24_59 : ¬ PathGood 2 4 (codeToTourney 7 524305) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524305 c
  have hm4001 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4015 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4029 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4003 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4045 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4048 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm3993 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4024 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4041 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4011 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4008 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4025 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4068 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4051 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4031 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4049 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4064 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4077 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4000 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4018 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4030 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4037 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4058 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4060 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4063 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4069 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4076 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4054 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hr4016 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 4 = false → R.eq 8 2 = false → R.eq 8 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 5 4 2 1 3 rfl
  have hr4035 : R.eq 19 17 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 6 2 0 1 rfl
  have hr4056 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4057 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 4 2 0 1 rfl
  have hr4062 : R.eq 19 17 = false → R.eq 19 2 = false → R.eq 19 4 = false → R.eq 17 2 = false → R.eq 17 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 4 6 2 1 3 rfl
  have hr4067 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4075 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 4 = false → R.eq 12 2 = false → R.eq 12 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 5 2 1 3 rfl
  have hr4078 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr4083 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4084 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 5 3 0 1 rfl
  have hr4005 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have hr4013 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr3999 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 6 5 3 0 rfl
  have hr3995 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr3991 : R.eq 19 18 = false → R.eq 19 3 = false → R.eq 19 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 4 6 3 0 1 rfl
  have c4091 : R.eq 2 14 = false → R.eq 4 8 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4015; let u2 := hm4029; hr4016 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4100 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4045; let u2 := hm4048; hr4035 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4111 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4024; let u2 := hm4041; hr4056 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4112 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4029; let u2 := hm4048; hr4057 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4115 : R.eq 2 19 = false → R.eq 4 17 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4008; let u2 := hm4045; hr4062 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4118 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4048; let u2 := hm4068; hr4067 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4122 : R.eq 2 20 = false → R.eq 4 12 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4025; let u2 := hm4051; hr4075 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4123 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4031; let u2 := hm4049; hr4078 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4128 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4024; let u2 := hm4031; hr4083 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4129 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4049; let u1 := hm4064; let u2 := hm4077; hr4084 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4133 : R.eq 13 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4018; let u2 := hm4029; let u3 := hm4030; let u4 := hm4037; let u5 := hm4049; let u6 := hm4058; let u7 := hm4060; let u8 := hm4063; let u9 := hm4064; let u10 := hm4069; let u11 := hm4076; let u12 := R.transF1 (R.symm 13 19 a0) u9; let u13 := R.transF1 (R.symm 13 19 a0) u0; let u14 := R.symm 14 5 (r4_2 hr4005 u7 a1 (R.symmF u10) (R.symmF u13) (R.symmF u3)); let u15 := R.symm 14 3 (r4_2 hr4013 u7 a1 (R.symmF u10) (R.symmF u12) (R.symmF u1)); let u16 := R.transF1 (R.symm 5 14 u14) u11; let u17 := R.transF1 (R.symm 5 14 u14) u6; let u18 := R.transF1 (R.symm 5 14 u14) u4; let u19 := R.transF1 (R.symm 3 14 u15) u5; let u20 := of_f (fun u_h => c4112 u_h u19 u16); let u21 := of_f (fun u_h => c4091 u17 u_h u18); R.transC u20 (R.symm 4 8 u21) u8
  have c4135 : R.eq 5 19 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4031; let u1 := hm4037; let u2 := hm4045; let u3 := hm4048; let u4 := hm4049; let u5 := hm4054; let u6 := hm4058; let u7 := hm4060; let u8 := hm4063; let u9 := hm4064; let u10 := hm4076; let u11 := hm4077; let u12 := R.transF2 (R.symm 5 19 a0) u5; let u13 := R.transF1 (R.symm 5 19 a0) u10; let u14 := R.transF2 (R.symm 5 19 a0) (R.symmF u7); let u15 := of_f (fun u_h => c4111 u14 u12 u_h); let u16 := R.transF1 (R.symm 9 20 u15) u0; let u17 := R.transF1 (R.symm 5 19 a0) u6; let u18 := R.transF1 (R.symm 5 19 a0) u1; let u19 := R.symm 19 3 (r4_2 hr3999 u5 (R.symmF a1) (R.symmF u11) (R.symmF u16) (R.symmF u9)); let u20 := of_f (fun u_h => c4115 u17 u_h u18); let u21 := R.transF1 (R.symm 3 19 u19) u4; let u22 := R.transF1 (R.symm 4 17 u20) u8; c4100 u22 u21 u13
  have c4136 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3993; let u1 := hm4000; let u2 := hm4030; let u3 := hm4054; let u4 := hm4060; let u5 := hm4069; let u6 := hm4077; let u7 := of_t (fun u_h => c4133 u_h a0); let u8 := of_t (fun u_h => c4135 u_h u7); let u9 := R.symm 20 5 (r4_4 hr3995 u3 (R.symmF u7) (R.symmF u8) (R.symmF u6) (R.symmF u1)); let u10 := R.symm 14 5 (r4_2 hr4005 u4 a0 (R.symmF u5) (R.symmF u8) (R.symmF u2)); R.transC (R.symm 5 14 u10) u9 u0
  have c4143 : R.eq 5 20 = true → False := fun a0 => let u0 := hm4018; let u1 := hm4037; let u2 := hm4041; let u3 := hm4049; let u4 := hm4058; let u5 := hm4063; let u6 := hm4068; let u7 := hm4076; let u8 := of_f (fun u_h => c4136 u_h); let u9 := R.transF1 u8 u0; let u10 := R.transF1 (R.symm 5 20 a0) u7; let u11 := R.transF1 (R.symm 5 20 a0) u4; let u12 := R.transF1 (R.symm 5 20 a0) u1; let u13 := R.transF1 (R.symm 5 20 a0) (R.symmF u2); let u14 := of_f (fun u_h => c4122 u11 u_h u12); let u15 := of_f (fun u_h => c4128 u9 u_h u13); let u16 := R.transF1 (R.symm 4 12 u14) u5; let u17 := R.transF1 (R.symm 3 20 u15) u3; c4118 u16 u17 u10
  have c4151 : R.eq 13 19 = false → False := fun a0 => let u0 := hm4000; let u1 := hm4054; let u2 := hm4077; let u3 := of_t (fun u_h => c4143 u_h); let u4 := of_t (fun u_h => c4135 u_h a0); hr3995 u1 (R.symmF a0) (R.symmF u4) (R.symmF u2) (R.symmF u3) (R.symmF u0)
  have c4159 : R.eq 0 14 = false → False := fun a0 => let u0 := hm4018; let u1 := hm4030; let u2 := hm4049; let u3 := hm4054; let u4 := hm4064; let u5 := hm4069; let u6 := of_f (fun u_h => c4136 u_h); let u7 := R.transF1 u6 u0; let u8 := R.transF1 u6 u1; let u9 := of_t (fun u_h => c4143 u_h); let u10 := of_f (fun u_h => c4111 u8 u9 u_h); let u11 := R.transF2 (R.symm 9 20 u10) (R.symmF u3); let u12 := of_f (fun u_h => c4151 u_h); let u13 := R.transF1 (R.symm 13 19 u12) u4; let u14 := R.transF1 (R.symm 14 18 u6) a0; let u15 := of_f (fun u_h => c4123 u_h a0 u7); let u16 := R.symm 19 0 (r4_2 hr3991 (R.symmF u5) (R.symmF u13) (R.symmF u0) (R.symmF u14) (R.symmF u2)); R.transC (R.symm 0 9 u15) u16 u11
  exact let u0 := hm3993; let u1 := hm4030; let u2 := hm4031; let u3 := hm4060; let u4 := of_f (fun u_h => c4136 u_h); let u5 := R.transF1 u4 u1; let u6 := of_t (fun u_h => c4143 u_h); let u7 := of_f (fun u_h => c4111 u5 u6 u_h); let u8 := R.transF1 (R.symm 9 20 u7) u2; let u9 := of_f (fun u_h => c4151 u_h); let u10 := R.transF2 (R.symm 13 19 u9) (R.symmF u3); let u11 := of_f (fun u_h => c4159 u_h); let u12 := R.transF2 (R.symm 0 14 u11) u0; let u13 := R.transF2 (R.symm 0 14 u11) (R.symmF u10); c4129 u13 u12 u8

theorem bad24_60 : ¬ PathGood 2 4 (codeToTourney 7 524368) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524368 c
  have hm4002 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4033 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4052 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4017 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4093 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4095 : R.eq 6 19 = false := hm2_of hnomono 0 4 6 rfl
  have hm4024 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4032 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4066 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4108 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4131 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4051 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4100 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4138 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4012 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm4040 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm3992 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4047 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4073 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4042 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4083 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4014 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4077 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4048 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4084 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4055 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4005 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4096 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4102 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4119 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm4001 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4038 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4054 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4081 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4111 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4116 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4117 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4132 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm3991 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4115 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4137 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hr4034 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 4 = false → R.eq 8 2 = false → R.eq 8 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 5 4 2 1 3 rfl
  have hr4037 : R.eq 3 6 = false → R.eq 3 19 = false → R.eq 3 20 = false → R.eq 6 19 = false → R.eq 6 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 3 0 4 6 5 rfl
  have hr4060 : R.eq 1 6 = false → R.eq 1 19 = false → R.eq 1 20 = false → R.eq 6 19 = false → R.eq 6 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 2 0 4 6 5 rfl
  have hr4067 : R.eq 6 7 = false → R.eq 6 4 = false → R.eq 6 5 = false → R.eq 7 4 = false → R.eq 7 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 0 4 1 3 2 rfl
  have hr4068 : R.eq 4 5 = false → R.eq 4 1 = false → R.eq 4 6 = false → R.eq 5 1 = false → R.eq 5 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 1 3 2 0 4 rfl
  have hr4070 : R.eq 5 2 = false → R.eq 5 0 = false → R.eq 5 6 = false → R.eq 2 0 = false → R.eq 2 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 3 2 1 0 4 rfl
  have hr4074 : R.eq 19 16 = false → R.eq 19 4 = false → R.eq 19 5 = false → R.eq 16 4 = false → R.eq 16 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 4 6 1 3 2 rfl
  have hr4099 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4101 : R.eq 20 11 = false → R.eq 20 4 = false → R.eq 20 5 = false → R.eq 11 4 = false → R.eq 11 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 6 5 1 3 2 rfl
  have hr4106 : R.eq 19 17 = false → R.eq 19 2 = false → R.eq 19 4 = false → R.eq 17 2 = false → R.eq 17 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 4 6 2 1 3 rfl
  have hr4130 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 4 = false → R.eq 12 2 = false → R.eq 12 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 5 2 1 3 rfl
  have hr4136 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4009 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have hr3994 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4031 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4023 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 6 = false → R.eq 12 1 = false → R.eq 12 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 6 5 2 0 4 rfl
  have c4157 : R.eq 2 14 = false → R.eq 4 8 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4033; let u2 := hm4052; hr4034 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4159 : R.eq 3 19 = false → R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4093; let u2 := hm4095; hr4037 u0 a0 a1 u2 a2 u1
  have c4170 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4093; let u2 := hm4095; hr4060 u0 a0 a1 u2 a2 u1
  have c4175 : R.eq 4 6 = false → R.eq 5 6 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4066; let u2 := hm4108; hr4067 u2 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u1
  have c4176 : R.eq 1 4 = false → R.eq 4 6 = false → R.eq 5 6 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4066; let u2 := hm4131; hr4068 u1 (R.symmF a0) a1 (R.symmF u2) a2 u0
  have c4177 : R.eq 0 5 = false → R.eq 2 6 = false → R.eq 5 6 = false → False := fun a0 a1 a2 => let u0 := hm4051; let u1 := hm4100; let u2 := hm4138; hr4070 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4179 : R.eq 4 19 = false → R.eq 5 16 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4040; let u2 := hm4066; hr4074 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4196 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm4047; let u2 := hm4073; hr4099 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4197 : R.eq 4 20 = false → R.eq 5 11 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4042; let u1 := hm4066; let u2 := hm4083; hr4101 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4201 : R.eq 2 19 = false → R.eq 4 17 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4014; let u2 := hm4077; hr4106 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4219 : R.eq 2 20 = false → R.eq 4 12 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4048; let u2 := hm4084; hr4130 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4223 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm4047; let u2 := hm4055; hr4136 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4236 : R.eq 5 19 = true → False := fun a0 => let u0 := hm4002; let u1 := hm4005; let u2 := hm4066; let u3 := hm4093; let u4 := hm4095; let u5 := hm4096; let u6 := hm4100; let u7 := hm4102; let u8 := hm4119; let u9 := hm4131; let u10 := hm4138; let u11 := R.transF2 (R.symm 5 19 a0) u3; let u12 := R.transF1 (R.symm 5 19 a0) u9; let u13 := R.transF2 (R.symm 5 19 a0) (R.symmF u7); let u14 := of_f (fun u_h => c4196 u13 u11 u_h); let u15 := R.transF1 (R.symm 9 20 u14) u8; let u16 := of_f (fun u_h => c4170 u12 u_h u15); let u17 := R.transF2 (R.symm 5 19 a0) (R.symmF u4); let u18 := R.transF1 (R.symm 5 19 a0) u6; let u19 := R.transF1 (R.symm 5 19 a0) u2; let u20 := R.transF1 (R.symm 1 20 u16) (R.symmF u1); let u21 := of_f (fun u_h => c4201 u18 u_h u19); let u22 := R.transF2 (R.symm 4 17 u21) u20; let u23 := R.transF1 u21 u1; let u24 := of_f (fun u_h => c4197 u22 u_h u11); let u25 := of_f (fun u_h => c4176 u23 u_h u17); let u26 := R.transF1 u24 u5; let u27 := of_f (fun u_h => c4177 u26 u_h u17); R.transC u27 (R.symm 4 6 u25) u0
  have c4237 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3992; let u1 := hm4001; let u2 := hm4038; let u3 := hm4052; let u4 := hm4054; let u5 := hm4066; let u6 := hm4081; let u7 := hm4093; let u8 := hm4095; let u9 := hm4100; let u10 := hm4102; let u11 := hm4108; let u12 := hm4111; let u13 := hm4116; let u14 := hm4117; let u15 := hm4132; let u16 := of_t (fun u_h => c4236 u_h); let u17 := R.symm 14 5 (r4_2 hr4009 u10 a0 (R.symmF u13) (R.symmF u16) (R.symmF u4)); let u18 := R.transF2 (R.symm 5 14 u17) u0; let u19 := R.symm 19 13 (r4_1 hr3994 u7 (R.symmF u16) (R.symmF u15) (R.symmF u18) (R.symmF u1)); let u20 := R.transF1 (R.symm 13 19 u19) u12; let u21 := R.transF1 (R.symm 5 14 u17) u9; let u22 := R.transF1 (R.symm 5 14 u17) u5; let u23 := R.transF2 (R.symm 5 14 u17) (R.symmF u14); let u24 := R.symm 14 3 (r4_2 hr4031 u10 a0 (R.symmF u13) (R.symmF u20) (R.symmF u2)); let u25 := of_f (fun u_h => c4157 u21 u_h u22); let u26 := R.transF2 (R.symm 3 14 u24) u0; let u27 := of_f (fun u_h => c4159 u20 u26 u_h); let u28 := R.transF2 (R.symm 4 8 u25) (R.symmF u6); let u29 := R.transF1 u27 u18; c4175 u28 u29 u23
  have c4244 : R.eq 3 20 = false → R.eq 3 19 = false → False := fun a0 a1 => let u0 := hm4038; let u1 := hm4093; let u2 := hm4095; let u3 := hm4119; let u4 := of_f (fun u_h => c4237 u_h); let u5 := R.transF1 u4 u0; let u6 := of_f (fun u_h => c4223 u5 a0 u_h); let u7 := of_f (fun u_h => c4159 a1 a0 u_h); R.transC u7 (R.symm 9 20 u6) u3
  have c4245 : R.eq 13 19 = true → False := fun a0 => let u0 := hm3991; let u1 := hm4017; let u2 := hm4024; let u3 := hm4048; let u4 := hm4054; let u5 := hm4055; let u6 := hm4084; let u7 := hm4093; let u8 := hm4095; let u9 := hm4100; let u10 := hm4111; let u11 := hm4115; let u12 := hm4131; let u13 := hm4137; let u14 := hm4138; let u15 := of_t (fun u_h => c4236 u_h); let u16 := of_f (fun u_h => c4237 u_h); let u17 := R.transF1 u16 u4; let u18 := R.transF1 (R.symm 13 19 a0) u10; let u19 := of_f (fun u_h => c4244 u_h u18); let u20 := R.transF1 (R.symm 3 20 u19) (R.symmF u1); let u21 := R.transF1 (R.symm 3 20 u19) (R.symmF u5); let u22 := R.transF1 (R.symm 3 20 u19) (R.symmF u0); let u23 := of_f (fun u_h => c4196 u17 u_h u21); let u24 := R.transF1 (R.symm 5 20 u23) u12; let u25 := R.transF1 (R.symm 5 20 u23) u9; let u26 := R.transF2 (R.symm 5 20 u23) (R.symmF u20); let u27 := of_f (fun u_h => c4170 u_h u24 u20); let u28 := R.symm 12 6 (r4_4 hr4023 (R.symmF u3) (R.symmF u24) (R.symmF u20) (R.symmF u11) u2); let u29 := of_f (fun u_h => c4219 u25 u_h u22); let u30 := R.transF1 u28 u6; let u31 := R.transF1 u29 u11; let u32 := of_f (fun u_h => c4177 u_h u30 u26); let u33 := R.transF1 (R.symm 1 19 u27) (R.symmF u31); let u34 := R.transF2 u32 u13; c4179 u33 u34 u15
  exact let u0 := hm4001; let u1 := hm4017; let u2 := hm4024; let u3 := hm4038; let u4 := hm4048; let u5 := hm4066; let u6 := hm4073; let u7 := hm4084; let u8 := hm4093; let u9 := hm4095; let u10 := hm4100; let u11 := hm4115; let u12 := hm4131; let u13 := hm4132; let u14 := hm4137; let u15 := hm4138; let u16 := of_t (fun u_h => c4236 u_h); let u17 := of_f (fun u_h => c4237 u_h); let u18 := R.transF1 u17 u3; let u19 := of_t (fun u_h => c4245 u_h); let u20 := R.symm 20 5 (r4_4 hr3994 u8 (R.symmF u19) (R.symmF u16) (R.symmF u13) (R.symmF u0)); let u21 := R.transF1 (R.symm 5 20 u20) u12; let u22 := R.transF1 (R.symm 5 20 u20) u10; let u23 := R.transF1 (R.symm 5 20 u20) u5; let u24 := R.transF1 (R.symm 5 20 u20) (R.symmF u6); let u25 := of_f (fun u_h => c4219 u22 u_h u23); let u26 := of_f (fun u_h => c4223 u18 u_h u24); let u27 := R.transF1 u25 u11; let u28 := R.transF1 (R.symm 3 20 u26) (R.symmF u1); let u29 := of_f (fun u_h => c4170 u_h u21 u28); let u30 := R.symm 12 6 (r4_4 hr4023 (R.symmF u4) (R.symmF u21) (R.symmF u28) (R.symmF u11) u2); let u31 := R.transF2 (R.symm 5 20 u20) (R.symmF u28); let u32 := R.transF1 (R.symm 1 19 u29) (R.symmF u27); let u33 := R.transF1 u30 u7; let u34 := of_f (fun u_h => c4179 u32 u_h u16); let u35 := of_f (fun u_h => c4177 u_h u33 u31); R.transC u35 u34 u14

theorem bad24_61 : ¬ PathGood 2 4 (codeToTourney 7 524417) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524417 c
  have hm3994 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm3999 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4127 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4008 : R.eq 7 19 = false := hm2_of hnomono 1 4 6 rfl
  have hm4083 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4121 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4024 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4004 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4094 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4032 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4044 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4007 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4072 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4075 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4067 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4021 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4096 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4110 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4088 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4048 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4109 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4055 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4076 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4103 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4000 : R.eq 0 7 = false := hm2_of hnomono 0 1 4 rfl
  have hm4015 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4056 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm4120 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4071 : R.eq 7 9 = false := hm2_of hnomono 1 4 3 rfl
  have hm4034 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4101 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4054 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4077 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hr4022 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 5 4 0 1 rfl
  have hr4025 : R.eq 7 19 = false → R.eq 7 20 = false → R.eq 7 13 = false → R.eq 19 20 = false → R.eq 19 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 1 4 6 5 3 rfl
  have hr4033 : R.eq 4 7 = false → R.eq 4 19 = false → R.eq 4 20 = false → R.eq 7 19 = false → R.eq 7 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 3 1 4 6 5 rfl
  have hr4041 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr4060 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4061 : R.eq 19 17 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 6 2 0 1 rfl
  have hr4092 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4095 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4105 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4108 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4125 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4126 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 5 3 0 1 rfl
  have hr4002 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 6 5 3 0 rfl
  have hr3996 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4023 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4006 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 7 = false → R.eq 12 2 = false → R.eq 12 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 6 5 2 1 4 rfl
  have c4139 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm3999; let u2 := hm4127; hr4022 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4140 : R.eq 7 13 = false → R.eq 7 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4083; let u2 := hm4121; hr4025 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c4145 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4024; let u2 := hm4083; hr4033 u1 a0 a1 u0 a2 u2
  have c4150 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4094; let u2 := hm4121; hr4041 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4161 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4032; let u2 := hm4044; hr4060 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4162 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4072; let u2 := hm4075; hr4061 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4183 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4044; let u2 := hm4067; hr4092 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4185 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4096; let u2 := hm4110; hr4095 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4192 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4083; let u1 := hm4088; let u2 := hm4121; hr4105 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4195 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4048; let u1 := hm4075; let u2 := hm4109; hr4108 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4206 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4044; let u2 := hm4055; hr4125 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4207 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4076; let u1 := hm4103; let u2 := hm4121; hr4126 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4213 : R.eq 9 20 = true → R.eq 7 13 = true → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4004; let u2 := hm4015; let u3 := hm4055; let u4 := hm4056; let u5 := hm4067; let u6 := hm4072; let u7 := hm4075; let u8 := hm4076; let u9 := hm4083; let u10 := hm4094; let u11 := hm4103; let u12 := hm4120; let u13 := hm4121; let u14 := R.transF1 (R.symm 7 13 a1) u0; let u15 := R.transF1 (R.symm 7 13 a1) u4; let u16 := R.transF1 (R.symm 9 20 a0) u3; let u17 := R.transF1 (R.symm 9 20 a0) u5; let u18 := R.symm 19 3 (r4_2 hr4002 u9 (R.symmF a2) (R.symmF u13) (R.symmF u16) (R.symmF u11)); let u19 := of_f (fun u_h => c4207 u14 u_h u16); let u20 := R.symm 19 5 (r4_2 hr3996 u9 (R.symmF a2) (R.symmF u13) (R.symmF u17) (R.symmF u1)); let u21 := of_f (fun u_h => c4150 u15 u_h u17); let u22 := R.transF1 (R.symm 3 19 u18) u8; let u23 := R.transF1 (R.symm 5 19 u20) u12; let u24 := R.trans 0 20 2 u19 (R.symm 2 20 u21); let u25 := of_f (fun u_h => c4162 u_h u22 u23); R.transC (R.symm 0 2 u24) u25 u2
  have c4214 : R.eq 4 20 = false → R.eq 9 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4096; let u1 := hm4121; let u2 := of_f (fun u_h => c4161 u_h a0 a1); let u3 := of_f (fun u_h => c4192 u_h a0 a2); R.transC (R.symm 4 14 u2) u3 u0
  have c4215 : R.eq 4 20 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3994; let u1 := hm4083; let u2 := hm4096; let u3 := hm4110; let u4 := R.transF2 (R.symm 4 20 a0) (R.symmF u1); let u5 := R.transF2 (R.symm 4 20 a0) (R.symmF u0); c4185 u5 u4 a1
  have c4216 : R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4071; let u1 := hm4083; let u2 := hm4121; let u3 := of_f (fun u_h => c4214 a0 u_h a1); let u4 := R.transF1 (R.symm 9 20 u3) u0; let u5 := of_t (fun u_h => c4213 u3 u_h a1); c4140 u5 u4 a1
  have c4217 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4000; let u1 := hm4034; let u2 := hm4076; let u3 := hm4083; let u4 := hm4088; let u5 := hm4096; let u6 := hm4101; let u7 := hm4103; let u8 := hm4110; let u9 := hm4127; let u10 := of_t (fun u_h => c4215 u_h a0); let u11 := of_f (fun u_h => c4216 u10 u_h); let u12 := R.transF1 (R.symm 13 19 u11) u4; let u13 := of_f (fun u_h => c4145 u12 u10 u_h); let u14 := R.transF1 (R.symm 13 19 u11) u7; let u15 := R.transF1 (R.symm 7 20 u13) u0; let u16 := R.transF1 (R.symm 7 20 u13) u6; let u17 := R.symm 14 3 (r4_2 hr4023 u5 a0 (R.symmF u8) (R.symmF u14) (R.symmF u1)); let u18 := of_f (fun u_h => c4139 u_h u15 u16); R.transC u18 (R.symm 3 14 u17) u2
  have c4224 : R.eq 4 20 = false → R.eq 4 19 = false → False := fun a0 a1 => let u0 := hm4021; let u1 := hm4071; let u2 := hm4083; let u3 := of_f (fun u_h => c4217 u_h); let u4 := R.transF1 u3 u0; let u5 := of_f (fun u_h => c4145 a1 a0 u_h); let u6 := of_f (fun u_h => c4161 u4 a0 u_h); R.transC u5 (R.symm 9 20 u6) u1
  have c4225 : R.eq 4 20 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4024; let u2 := hm4032; let u3 := hm4034; let u4 := hm4048; let u5 := hm4054; let u6 := hm4056; let u7 := hm4076; let u8 := hm4077; let u9 := hm4094; let u10 := hm4109; let u11 := hm4120; let u12 := of_f (fun u_h => c4217 u_h); let u13 := R.transF1 u12 u3; let u14 := R.transF1 u12 u5; let u15 := R.transF1 (R.symm 4 20 a0) (R.symmF u2); let u16 := R.transF1 (R.symm 4 20 a0) (R.symmF u1); let u17 := of_f (fun u_h => c4206 u13 u_h u15); let u18 := of_f (fun u_h => c4183 u14 u_h u15); let u19 := R.transF1 (R.symm 3 20 u17) u7; let u20 := R.transF1 (R.symm 5 20 u18) u11; let u21 := R.transF1 (R.symm 5 20 u18) u9; let u22 := of_f (fun u_h => c4195 u_h u19 u20); let u23 := R.symm 12 7 (r4_4 hr4006 (R.symmF u4) (R.symmF u21) (R.symmF u16) (R.symmF u8) u6); R.transC u22 (R.symm 7 12 u23) u0
  exact let u0 := hm4088; let u1 := of_t (fun u_h => c4225 u_h); let u2 := of_f (fun u_h => c4224 u1 u_h); let u3 := of_f (fun u_h => c4216 u1 u_h); R.transC u2 (R.symm 13 19 u3) u0

theorem bad24_62 : ¬ PathGood 2 4 (codeToTourney 7 524549) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524549 c
  have hm3996 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4058 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4107 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4006 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4035 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4081 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4097 : R.eq 8 19 = false := hm2_of hnomono 2 4 6 rfl
  have hm4114 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4019 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4031 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4053 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4057 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4041 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4052 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4042 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4055 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4077 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4069 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4007 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4084 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4076 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4103 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4001 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4028 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4033 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm4056 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4093 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4094 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4098 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4104 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4113 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hr4026 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 5 4 1 2 rfl
  have hr4115 : R.eq 8 19 = false → R.eq 8 20 = false → R.eq 8 13 = false → R.eq 19 20 = false → R.eq 19 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 2 4 6 5 3 rfl
  have hr3999 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4051 : R.eq 20 12 = false → R.eq 20 8 = false → R.eq 20 9 = false → R.eq 12 8 = false → R.eq 12 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 6 5 2 4 3 rfl
  have hr4061 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 3 = false → R.eq 8 9 = false → R.eq 8 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 5 2 4 3 0 rfl
  have hr4062 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4080 : R.eq 18 3 = false → R.eq 18 0 = false → R.eq 18 2 = false → R.eq 3 0 = false → R.eq 3 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 6 3 0 1 2 rfl
  have hr4089 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4095 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4101 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4110 : R.eq 5 8 = false → R.eq 5 19 = false → R.eq 5 20 = false → R.eq 8 19 = false → R.eq 8 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 3 2 4 6 5 rfl
  have hr4119 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4017 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have hr4036 : R.eq 8 19 = false → R.eq 8 18 = false → R.eq 8 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 2 4 6 3 0 rfl
  have hr4030 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have c4133 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4058; let u2 := hm4107; hr4026 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4135 : R.eq 5 19 = false → R.eq 8 13 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4035; let u2 := hm4081; let u3 := hm4097; let u4 := hm4114; let u5 := r4_1 hr4115 u3 a1 u2 (R.symmF a2) (R.symmF u4); let u6 := R.symm 20 5 (r4_4 hr3999 u2 (R.symmF a2) (R.symmF a0) (R.symmF u4) (R.symmF u0)); R.transC u6 (R.symm 8 20 u5) u1
  have c4144 : R.eq 8 20 = false → R.eq 9 12 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4031; let u2 := hm4053; hr4051 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4148 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4031; let u2 := hm4057; hr4061 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c4149 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4041; let u2 := hm4052; hr4062 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4159 : R.eq 0 18 = false → R.eq 2 3 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4042; let u1 := hm4055; let u2 := hm4077; hr4080 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4166 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4052; let u2 := hm4069; hr4089 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4170 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4084; let u2 := hm4114; hr4095 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4174 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4076; let u2 := hm4103; hr4101 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4179 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4081; let u2 := hm4097; hr4110 u0 a0 a1 u2 a2 u1
  have c4182 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4081; let u1 := hm4097; let u2 := hm4114; hr4115 u1 a1 a0 u0 (R.symmF a2) (R.symmF u2)
  have c4186 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4052; let u2 := hm4057; hr4119 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4193 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm4001; let u1 := hm4006; let u2 := hm4007; let u3 := hm4019; let u4 := hm4028; let u5 := hm4033; let u6 := hm4056; let u7 := hm4058; let u8 := hm4107; let u9 := R.transF1 (R.symm 13 19 a0) u1; let u10 := R.transF1 (R.symm 18 20 a1) u6; let u11 := R.transF1 (R.symm 18 20 a1) u4; let u12 := of_f (fun u_h => c4179 u9 u10 u_h); let u13 := R.transF1 (R.symm 8 20 u12) (R.symmF u3); let u14 := of_f (fun u_h => c4149 u_h u11 u13); let u15 := R.transF1 (R.symm 8 20 u12) u5; let u16 := R.transF1 (R.symm 8 20 u12) u0; let u17 := R.transF1 (R.symm 4 14 u14) u2; c4133 u17 u15 u16
  have c4194 : R.eq 18 20 = true → False := fun a0 => let u0 := hm4006; let u1 := hm4019; let u2 := hm4028; let u3 := hm4033; let u4 := hm4053; let u5 := hm4055; let u6 := hm4056; let u7 := hm4077; let u8 := hm4081; let u9 := hm4093; let u10 := hm4094; let u11 := hm4098; let u12 := hm4103; let u13 := hm4114; let u14 := of_t (fun u_h => c4193 u_h a0); let u15 := R.transF1 (R.symm 18 20 a0) u6; let u16 := R.transF1 (R.symm 18 20 a0) u2; let u17 := R.symm 19 5 (r4_2 hr3999 u8 (R.symmF u14) (R.symmF u13) (R.symmF u15) (R.symmF u0)); let u18 := R.transF2 (R.symm 5 19 u17) (R.symmF u9); let u19 := of_f (fun u_h => c4166 u18 u15 u_h); let u20 := R.transF2 (R.symm 9 20 u19) (R.symmF u4); let u21 := R.transF1 (R.symm 9 20 u19) u1; let u22 := of_f (fun u_h => c4182 u_h u21 u14); let u23 := R.transF1 u22 u11; let u24 := R.transF1 (R.symm 8 13 u22) u3; let u25 := of_f (fun u_h => c4148 u23 u_h u20); let u26 := of_f (fun u_h => c4170 u24 u_h u16); let u27 := R.transF1 (R.symm 3 12 u25) u7; let u28 := R.transF1 (R.symm 2 20 u26) u5; let u29 := R.transF1 (R.symm 2 20 u26) u10; c4174 u27 u28 u29
  have c4195 : R.eq 8 20 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4019; let u1 := hm4035; let u2 := hm4093; let u3 := hm4097; let u4 := hm4114; let u5 := R.transF1 (R.symm 8 20 a0) (R.symmF u0); let u6 := R.transF1 (R.symm 8 20 a0) u1; let u7 := of_f (fun u_h => c4166 u_h u6 u5); let u8 := R.transF2 (R.symm 5 14 u7) u2; let u9 := R.transF2 (R.symm 8 20 a0) (R.symmF u4); c4135 u8 u9 a1
  have c4196 : R.eq 9 20 = true → R.eq 8 13 = true → False := fun a0 a1 => let u0 := hm4033; let u1 := hm4041; let u2 := hm4053; let u3 := hm4055; let u4 := hm4077; let u5 := hm4094; let u6 := hm4098; let u7 := hm4103; let u8 := hm4114; let u9 := R.transF2 (R.symm 9 20 a0) (R.symmF u2); let u10 := R.transF1 (R.symm 9 20 a0) u1; let u11 := R.transF1 a1 u6; let u12 := R.transF1 (R.symm 8 13 a1) u0; let u13 := of_f (fun u_h => c4148 u11 u_h u9); let u14 := of_f (fun u_h => c4170 u12 u_h u10); let u15 := R.transF1 (R.symm 3 12 u13) u4; let u16 := R.transF1 (R.symm 2 20 u14) u3; let u17 := of_f (fun u_h => c4174 u15 u16 u_h); R.transC u17 (R.symm 2 20 u14) u5
  have c4197 : R.eq 5 20 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4093; let u1 := of_t (fun u_h => c4195 u_h a1); let u2 := of_f (fun u_h => c4179 u_h a0 u1); let u3 := of_f (fun u_h => c4182 u_h u1 a1); let u4 := R.transF2 (R.symm 5 19 u2) (R.symmF u0); let u5 := of_f (fun u_h => c4166 u4 a0 u_h); c4196 u5 u3
  have c4198 : R.eq 5 20 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3996; let u1 := hm4056; let u2 := hm4081; let u3 := hm4093; let u4 := hm4104; let u5 := R.transF2 (R.symm 5 20 a0) (R.symmF u2); let u6 := R.transF2 (R.symm 5 20 a0) (R.symmF u0); hr4017 u3 a1 (R.symmF u6) (R.symmF u4) (R.symmF u5) (R.symmF u1)
  have c4199 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3996; let u1 := hm4006; let u2 := hm4042; let u3 := hm4093; let u4 := hm4097; let u5 := hm4098; let u6 := hm4104; let u7 := of_t (fun u_h => c4194 u_h); let u8 := of_t (fun u_h => c4198 u_h a0); let u9 := of_f (fun u_h => c4197 u8 u_h); let u10 := R.transF1 (R.symm 13 19 u9) u1; let u11 := of_f (fun u_h => c4179 u10 u8 u_h); let u12 := R.transF1 (R.symm 13 19 u9) u5; let u13 := R.transF2 (R.symm 8 20 u11) (R.symmF u0); let u14 := R.transF2 (R.symm 8 20 u11) (R.symmF u7); let u15 := R.symm 8 3 (r4_2 hr4036 u4 u14 (R.symmF u6) (R.symmF u12) (R.symmF u2)); let u16 := R.symm 14 3 (r4_2 hr4030 u3 a0 (R.symmF u6) (R.symmF u12) (R.symmF u2)); R.transC (R.symm 3 8 u15) u16 u13
  have c4206 : R.eq 5 20 = false → R.eq 5 19 = false → False := fun a0 a1 => let u0 := hm4019; let u1 := hm4056; let u2 := of_f (fun u_h => c4199 u_h); let u3 := R.transF1 u2 u1; let u4 := of_f (fun u_h => c4179 a1 a0 u_h); let u5 := of_f (fun u_h => c4166 u3 a0 u_h); R.transC u4 (R.symm 9 20 u5) u0
  have c4207 : R.eq 5 20 = true → False := fun a0 => let u0 := hm4007; let u1 := hm4028; let u2 := hm4033; let u3 := hm4035; let u4 := hm4042; let u5 := hm4052; let u6 := hm4053; let u7 := hm4069; let u8 := hm4077; let u9 := hm4081; let u10 := hm4097; let u11 := hm4103; let u12 := hm4104; let u13 := hm4113; let u14 := of_f (fun u_h => c4199 u_h); let u15 := R.transF1 u14 u4; let u16 := R.transF1 (R.symm 14 18 u14) u5; let u17 := R.transF1 u14 u1; let u18 := R.transF1 (R.symm 5 20 a0) u13; let u19 := R.transF1 (R.symm 5 20 a0) (R.symmF u7); let u20 := R.transF1 (R.symm 5 20 a0) (R.symmF u3); let u21 := of_f (fun u_h => c4186 u15 u_h u19); let u22 := of_f (fun u_h => c4149 u17 u_h u19); let u23 := of_f (fun u_h => c4144 u20 u_h u19); let u24 := R.transF1 (R.symm 3 20 u21) u8; let u25 := R.transF2 (R.symm 3 20 u21) (R.symmF u9); let u26 := R.transF2 (R.symm 3 20 u21) (R.symmF u20); let u27 := R.trans 3 20 4 u21 (R.symm 4 20 u22); let u28 := R.transF2 u23 u16; let u29 := of_f (fun u_h => c4174 u_h u24 u18); let u30 := r4_1 hr4036 u10 (R.symmF u26) (R.symmF u12) (R.symmF u25) (R.symmF u4); let u31 := R.transF1 u27 u0; let u32 := R.transF2 (R.symm 0 12 u29) u28; let u33 := R.transF1 (R.symm 8 18 u30) u2; c4159 u32 u31 u33
  exact let u0 := hm4006; let u1 := of_t (fun u_h => c4207 u_h); let u2 := of_f (fun u_h => c4206 u1 u_h); let u3 := of_f (fun u_h => c4197 u1 u_h); R.transC u2 (R.symm 13 19 u3) u0

theorem bad24_63 : ¬ PathGood 2 4 (codeToTourney 7 524556) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524556 c
  have hm3996 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4065 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4118 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4008 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4037 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4109 : R.eq 8 19 = false := hm2_of hnomono 2 4 6 rfl
  have hm4047 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4058 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm3993 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm4010 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4036 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm4050 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4086 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4142 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4075 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4032 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4105 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4115 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4090 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4094 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4125 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4052 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4095 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4013 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4081 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4127 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4020 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4048 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4087 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm4088 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4108 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4124 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4064 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4001 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm3992 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4034 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4059 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4114 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hr4028 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 5 4 1 2 rfl
  have hr4035 : R.eq 13 5 = false → R.eq 13 8 = false → R.eq 13 19 = false → R.eq 5 8 = false → R.eq 5 19 = false → R.eq 8 19 = false → False := hr4_of hnorain 5 3 2 4 6 rfl
  have hr4070 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4074 : R.eq 3 4 = false → R.eq 3 2 = false → R.eq 3 8 = false → R.eq 4 2 = false → R.eq 4 8 = false → R.eq 2 8 = false → False := hr4_of hnorain 0 3 1 2 4 rfl
  have hr4091 : R.eq 19 16 = false → R.eq 19 0 = false → R.eq 19 3 = false → R.eq 16 0 = false → R.eq 16 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 4 6 1 0 3 rfl
  have hr4101 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4102 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4110 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4112 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 3 = false → R.eq 11 0 = false → R.eq 11 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 6 5 1 0 3 rfl
  have hr4121 : R.eq 5 8 = false → R.eq 5 19 = false → R.eq 5 20 = false → R.eq 8 19 = false → R.eq 8 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 3 2 4 6 5 rfl
  have hr4126 : R.eq 8 19 = false → R.eq 8 20 = false → R.eq 8 13 = false → R.eq 19 20 = false → R.eq 19 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 2 4 6 5 3 rfl
  have hr4128 : R.eq 19 17 = false → R.eq 19 1 = false → R.eq 19 3 = false → R.eq 17 1 = false → R.eq 17 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 4 6 2 0 3 rfl
  have hr4017 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have hr3991 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 3 = false → R.eq 12 1 = false → R.eq 12 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 6 5 2 0 3 rfl
  have c4151 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4065; let u2 := hm4118; hr4028 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4155 : R.eq 5 19 = false → R.eq 8 13 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4037; let u2 := hm4109; hr4035 (R.symmF u0) (R.symmF a1) a2 u1 a0 u2
  have c4176 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4047; let u2 := hm4058; hr4070 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4180 : R.eq 2 3 = false → R.eq 3 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4010; let u2 := hm4036; hr4074 u0 (R.symmF a0) a1 (R.symmF u1) a2 u2
  have c4188 : R.eq 0 19 = false → R.eq 3 16 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4086; let u2 := hm4142; hr4091 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4196 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4058; let u2 := hm4075; hr4101 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4197 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4105; let u2 := hm4115; hr4102 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4201 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4090; let u1 := hm4094; let u2 := hm4125; hr4110 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4203 : R.eq 0 20 = false → R.eq 3 11 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4052; let u1 := hm4086; let u2 := hm4095; hr4112 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4209 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4037; let u1 := hm4090; let u2 := hm4109; hr4121 u0 a0 a1 u2 a2 u1
  have c4212 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4090; let u1 := hm4109; let u2 := hm4125; hr4126 u1 a1 a0 u0 (R.symmF a2) (R.symmF u2)
  have c4213 : R.eq 1 19 = false → R.eq 3 17 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4081; let u2 := hm4127; hr4128 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4229 : R.eq 8 20 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4020; let u1 := hm4037; let u2 := hm4105; let u3 := hm4109; let u4 := hm4125; let u5 := R.transF1 (R.symm 8 20 a0) (R.symmF u0); let u6 := R.transF1 (R.symm 8 20 a0) u1; let u7 := of_f (fun u_h => c4196 u_h u6 u5); let u8 := R.transF2 (R.symm 5 14 u7) u2; let u9 := R.transF2 (R.symm 8 20 a0) (R.symmF u4); c4155 u8 u9 a1
  have c4230 : R.eq 5 20 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4047; let u1 := hm4048; let u2 := hm4087; let u3 := hm4088; let u4 := hm4094; let u5 := hm4105; let u6 := hm4108; let u7 := hm4124; let u8 := hm4125; let u9 := hm4142; let u10 := of_t (fun u_h => c4229 u_h a1); let u11 := of_f (fun u_h => c4209 u_h a0 u10); let u12 := of_f (fun u_h => c4212 u_h u10 a1); let u13 := R.transF1 (R.symm 5 19 u11) u7; let u14 := R.transF1 (R.symm 5 19 u11) u3; let u15 := R.transF2 (R.symm 5 19 u11) (R.symmF u5); let u16 := of_f (fun u_h => c4196 u15 a0 u_h); let u17 := R.transF1 u12 u4; let u18 := of_f (fun u_h => c4213 u13 u_h u14); let u19 := R.transF1 (R.symm 9 20 u16) u0; let u20 := R.transF2 (R.symm 3 17 u18) (R.symmF u2); let u21 := of_f (fun u_h => c4180 u_h u20 u17); let u22 := of_f (fun u_h => c4201 u_h u19 a1); let u23 := R.transF2 u21 u1; let u24 := R.transF1 (R.symm 4 19 u22) u6; c4188 u24 u23 u14
  have c4231 : R.eq 5 20 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3996; let u1 := hm4064; let u2 := hm4090; let u3 := hm4105; let u4 := hm4115; let u5 := R.transF2 (R.symm 5 20 a0) (R.symmF u2); let u6 := R.transF2 (R.symm 5 20 a0) (R.symmF u0); hr4017 u3 a1 (R.symmF u6) (R.symmF u4) (R.symmF u5) (R.symmF u1)
  have c4232 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4001; let u1 := hm4008; let u2 := hm4010; let u3 := hm4036; let u4 := hm4065; let u5 := hm4094; let u6 := hm4105; let u7 := hm4115; let u8 := hm4118; let u9 := of_t (fun u_h => c4231 u_h a0); let u10 := of_f (fun u_h => c4230 u9 u_h); let u11 := R.transF1 (R.symm 13 19 u10) u1; let u12 := of_f (fun u_h => c4209 u11 u9 u_h); let u13 := R.transF1 (R.symm 13 19 u10) u5; let u14 := R.transF1 (R.symm 8 20 u12) u3; let u15 := R.transF1 (R.symm 8 20 u12) u0; let u16 := of_f (fun u_h => c4197 u_h u13 a0); let u17 := of_f (fun u_h => c4151 u_h u14 u15); R.transC u17 (R.symm 4 14 u16) u2
  have c4238 : R.eq 5 20 = false → R.eq 5 19 = false → False := fun a0 a1 => let u0 := hm4020; let u1 := hm4064; let u2 := of_f (fun u_h => c4232 u_h); let u3 := R.transF1 u2 u1; let u4 := of_f (fun u_h => c4209 a1 a0 u_h); let u5 := of_f (fun u_h => c4196 u3 a0 u_h); R.transC u4 (R.symm 9 20 u5) u0
  have c4239 : R.eq 5 20 = true → False := fun a0 => let u0 := hm3992; let u1 := hm4032; let u2 := hm4034; let u3 := hm4037; let u4 := hm4059; let u5 := hm4075; let u6 := hm4088; let u7 := hm4108; let u8 := hm4114; let u9 := hm4124; let u10 := hm4127; let u11 := of_f (fun u_h => c4232 u_h); let u12 := R.transF1 u11 u1; let u13 := R.transF1 (R.symm 5 20 a0) u9; let u14 := R.transF1 (R.symm 5 20 a0) u6; let u15 := R.transF1 (R.symm 5 20 a0) (R.symmF u5); let u16 := R.transF1 (R.symm 5 20 a0) (R.symmF u3); let u17 := R.symm 12 3 (r4_4 hr3991 (R.symmF u4) (R.symmF u13) (R.symmF u14) (R.symmF u8) u10); let u18 := of_f (fun u_h => c4176 u12 u_h u15); let u19 := R.transF2 (R.symm 3 12 u17) (R.symmF u2); let u20 := R.transF1 (R.symm 4 20 u18) u7; let u21 := R.transF2 (R.symm 4 20 u18) (R.symmF u16); let u22 := of_f (fun u_h => c4180 u_h u19 u21); let u23 := of_f (fun u_h => c4203 u20 u_h u14); R.transC u22 u23 u0
  exact let u0 := hm4008; let u1 := of_t (fun u_h => c4239 u_h); let u2 := of_f (fun u_h => c4238 u1 u_h); let u3 := of_f (fun u_h => c4230 u1 u_h); R.transC u2 (R.symm 13 19 u3) u0

theorem bad24_64 : ¬ PathGood 2 4 (codeToTourney 7 525572) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 525572 c
  have hm4014 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4051 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4140 : R.eq 8 19 = false := hm2_of hnomono 2 4 6 rfl
  have hm4020 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm4134 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4151 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4015 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4038 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm4123 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4096 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm4065 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4092 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm4188 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4073 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4093 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4043 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4003 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4008 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4028 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4062 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4139 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4119 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4166 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4046 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4185 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm4063 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4049 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm4064 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4075 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4080 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4142 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4079 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4154 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr4047 : R.eq 13 5 = false → R.eq 13 8 = false → R.eq 13 19 = false → R.eq 5 8 = false → R.eq 5 19 = false → R.eq 8 19 = false → False := hr4_of hnorain 5 3 2 4 6 rfl
  have hr4058 : R.eq 10 14 = false → R.eq 10 19 = false → R.eq 10 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 0 5 4 6 3 rfl
  have hr4061 : R.eq 10 13 = false → R.eq 10 4 = false → R.eq 10 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 0 5 3 1 2 rfl
  have hr4115 : R.eq 3 10 = false → R.eq 3 14 = false → R.eq 3 19 = false → R.eq 10 14 = false → R.eq 10 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 0 5 4 6 rfl
  have hr4118 : R.eq 19 16 = false → R.eq 19 0 = false → R.eq 19 10 = false → R.eq 16 0 = false → R.eq 16 10 = false → R.eq 0 10 = false → False := hr4_of hnorain 4 6 1 0 5 rfl
  have hr4129 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4131 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4133 : R.eq 5 8 = false → R.eq 5 7 = false → R.eq 5 0 = false → R.eq 8 7 = false → R.eq 8 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 3 2 4 1 0 rfl
  have hr4145 : R.eq 8 9 = false → R.eq 8 4 = false → R.eq 8 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 4 3 1 0 rfl
  have hr4168 : R.eq 8 19 = false → R.eq 8 20 = false → R.eq 8 13 = false → R.eq 19 20 = false → R.eq 19 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 2 4 6 5 3 rfl
  have hr4175 : R.eq 3 10 = false → R.eq 3 12 = false → R.eq 3 8 = false → R.eq 10 12 = false → R.eq 10 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 3 0 5 2 4 rfl
  have hr3998 : R.eq 8 9 = false → R.eq 8 3 = false → R.eq 8 10 = false → R.eq 9 3 = false → R.eq 9 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 2 4 3 0 5 rfl
  have hr4013 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 6 5 3 0 rfl
  have hr4026 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have hr4022 : R.eq 19 18 = false → R.eq 19 4 = false → R.eq 19 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 6 3 1 0 rfl
  have c4198 : R.eq 5 19 = false → R.eq 8 13 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4051; let u2 := hm4140; hr4047 (R.symmF u0) (R.symmF a1) a2 u1 a0 u2
  have c4206 : R.eq 10 18 = false → R.eq 10 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4134; let u2 := hm4151; hr4058 u0 a1 a0 u1 a2 (R.symmF u2)
  have c4208 : R.eq 2 10 = false → R.eq 4 10 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4038; let u2 := hm4123; hr4061 u1 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u0)
  have c4244 : R.eq 3 14 = false → R.eq 3 19 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4096; let u2 := hm4134; hr4115 u1 a0 a1 u0 a2 u2
  have c4247 : R.eq 0 19 = false → R.eq 10 16 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4065; let u1 := hm4092; let u2 := hm4188; hr4118 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4255 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4073; let u2 := hm4093; hr4129 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4257 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4043; let u1 := hm4134; let u2 := hm4151; hr4131 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4259 : R.eq 0 5 = false → R.eq 0 8 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4008; let u2 := hm4051; hr4133 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4266 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4062; let u2 := hm4139; hr4145 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4283 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4119; let u1 := hm4140; let u2 := hm4166; hr4168 u1 a1 a0 u0 (R.symmF a2) (R.symmF u2)
  have c4290 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 8 10 = false → False := fun a0 a1 a2 => let u0 := hm4046; let u1 := hm4096; let u2 := hm4185; hr4175 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4300 : R.eq 3 19 = false → R.eq 10 18 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4063; let u1 := hm4134; let u2 := hm4151; let u3 := of_f (fun u_h => c4244 u_h a0 a2); let u4 := R.transF2 u3 u0; c4206 a1 a2 u4
  have c4304 : R.eq 8 13 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4028; let u1 := hm4038; let u2 := hm4049; let u3 := hm4062; let u4 := hm4064; let u5 := hm4075; let u6 := hm4080; let u7 := hm4092; let u8 := hm4096; let u9 := hm4119; let u10 := hm4123; let u11 := hm4140; let u12 := hm4142; let u13 := hm4166; let u14 := hm4185; let u15 := hm4188; let u16 := R.transF1 a0 u12; let u17 := R.transF2 (R.symm 8 13 a0) (R.symmF u1); let u18 := R.transF1 (R.symm 8 13 a0) u2; let u19 := R.transF1 a0 u10; let u20 := of_f (fun u_h => c4290 u16 u_h u17); let u21 := r4_4 hr3998 u0 (R.symmF u16) u17 (R.symmF u6) u8; let u22 := R.transF2 (R.symm 3 12 u20) u5; let u23 := R.transF1 u21 u7; let u24 := R.transF1 (R.symm 9 10 u21) u3; let u25 := R.symm 19 3 (r4_2 hr4013 u9 (R.symmF a1) (R.symmF u13) (R.symmF u22) (R.symmF u12)); let u26 := of_f (fun u_h => c4266 u_h u23 u19); let u27 := R.transF2 (R.symm 0 8 u26) u11; let u28 := of_f (fun u_h => c4208 u_h u24 u18); let u29 := R.transF1 (R.symm 3 19 u25) (R.symmF u8); let u30 := of_f (fun u_h => c4247 u27 u_h u29); R.transC u28 u30 u4
  have c4305 : R.eq 8 13 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4028; let u1 := hm4051; let u2 := hm4119; let u3 := hm4134; let u4 := hm4140; let u5 := of_f (fun u_h => c4198 u_h a0 a1); let u6 := of_f (fun u_h => c4283 a0 u_h a1); let u7 := R.transF2 (R.symm 5 19 u5) u2; let u8 := R.transF2 (R.symm 5 19 u5) (R.symmF u3); let u9 := R.transF1 (R.symm 8 20 u6) (R.symmF u0); c4255 u8 u7 u9
  have c4306 : R.eq 13 19 = false → False := fun a0 => let u0 := of_t (fun u_h => c4304 u_h a0); c4305 u0 a0
  exact let u0 := hm4014; let u1 := hm4038; let u2 := hm4043; let u3 := hm4063; let u4 := hm4079; let u5 := hm4092; let u6 := hm4123; let u7 := hm4134; let u8 := hm4139; let u9 := hm4140; let u10 := hm4142; let u11 := hm4151; let u12 := hm4154; let u13 := of_f (fun u_h => c4306 u_h); let u14 := R.transF1 (R.symm 13 19 u13) u10; let u15 := R.transF1 (R.symm 13 19 u13) u1; let u16 := R.transF1 (R.symm 13 19 u13) u6; let u17 := R.transF1 (R.symm 13 19 u13) u0; let u18 := of_f (fun u_h => c4244 u_h u14 u15); let u19 := of_f (fun u_h => c4300 u14 u_h u15); let u20 := R.transF2 u18 u3; let u21 := R.transF1 (R.symm 10 18 u19) u5; let u22 := of_f (fun u_h => c4257 u_h u16 u20); let u23 := R.symm 14 5 (r4_2 hr4026 u7 u20 (R.symmF u11) (R.symmF u17) (R.symmF u4)); let u24 := R.symm 19 0 (r4_2 hr4022 (R.symmF u11) (R.symmF u16) (R.symmF u2) (R.symmF u21) (R.symmF u8)); let u25 := R.transF1 (R.symm 4 14 u22) u8; let u26 := R.transF1 u23 u25; let u27 := R.transF2 (R.symm 5 14 u23) (R.symmF u12); let u28 := R.transF2 (R.symm 0 19 u24) (R.symmF u9); c4259 u26 u28 u27

theorem bad24_65 : ¬ PathGood 2 4 (codeToTourney 7 559362) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 559362 c
  have hm4022 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4067 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4165 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4201 : R.eq 8 19 = false := hm2_of hnomono 2 4 6 rfl
  have hm4234 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4060 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4143 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4190 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4192 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4213 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4006 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4096 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4125 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4016 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4052 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4063 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4134 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4173 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4085 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4144 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4253 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4051 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm4083 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4108 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4141 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4204 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4212 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4238 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4009 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm4039 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4079 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4109 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4200 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4069 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4123 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4128 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm4100 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hr4236 : R.eq 8 19 = false → R.eq 8 20 = false → R.eq 8 13 = false → R.eq 19 20 = false → R.eq 19 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 2 4 6 5 3 rfl
  have hr4011 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4119 : R.eq 4 11 = false → R.eq 4 14 = false → R.eq 4 19 = false → R.eq 11 14 = false → R.eq 11 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 1 5 4 6 rfl
  have hr4139 : R.eq 11 14 = false → R.eq 11 19 = false → R.eq 11 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 1 5 4 6 3 rfl
  have hr4180 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4182 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 5 4 0 2 rfl
  have hr4186 : R.eq 4 11 = false → R.eq 4 12 = false → R.eq 4 8 = false → R.eq 11 12 = false → R.eq 11 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 3 1 5 2 4 rfl
  have hr4206 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4214 : R.eq 19 16 = false → R.eq 19 0 = false → R.eq 19 1 = false → R.eq 16 0 = false → R.eq 16 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 4 6 1 0 2 rfl
  have hr4062 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr3998 : R.eq 11 13 = false → R.eq 11 5 = false → R.eq 11 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 1 5 3 2 4 rfl
  have hr4000 : R.eq 11 14 = false → R.eq 11 6 = false → R.eq 11 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 1 5 4 0 2 rfl
  have hr4021 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 6 5 3 0 rfl
  have hr4040 : R.eq 11 13 = false → R.eq 11 3 = false → R.eq 11 1 = false → R.eq 13 3 = false → R.eq 13 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 1 5 3 0 2 rfl
  have hr4014 : R.eq 8 9 = false → R.eq 8 4 = false → R.eq 8 11 = false → R.eq 9 4 = false → R.eq 9 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 2 4 3 1 5 rfl
  have hr4066 : R.eq 8 6 = false → R.eq 8 15 = false → R.eq 8 18 = false → R.eq 6 15 = false → R.eq 6 18 = false → R.eq 15 18 = false → False := hr4_of hnorain 2 4 0 6 3 rfl
  have c4272 : R.eq 5 19 = false → R.eq 8 13 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4067; let u2 := hm4165; let u3 := hm4201; let u4 := hm4234; let u5 := r4_1 hr4236 u3 a1 u2 (R.symmF a2) (R.symmF u4); let u6 := R.symm 20 5 (r4_4 hr4011 u2 (R.symmF a2) (R.symmF a0) (R.symmF u4) (R.symmF u0)); R.transC u6 (R.symm 8 20 u5) u1
  have c4298 : R.eq 4 19 = false → R.eq 11 18 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4060; let u1 := hm4143; let u2 := hm4190; let u3 := hm4192; let u4 := hm4213; let u5 := r4_1 hr4119 u1 a0 u2 a2 u3; let u6 := R.transF2 u5 u0; hr4139 u2 a2 a1 u3 u6 (R.symmF u4)
  have c4358 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4096; let u2 := hm4125; hr4180 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4359 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4016; let u2 := hm4052; hr4182 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4363 : R.eq 4 8 = false → R.eq 4 12 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4063; let u1 := hm4134; let u2 := hm4143; hr4186 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c4377 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4165; let u1 := hm4173; let u2 := hm4234; hr4206 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4383 : R.eq 0 19 = false → R.eq 1 16 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4085; let u1 := hm4144; let u2 := hm4253; hr4214 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4400 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4165; let u1 := hm4201; let u2 := hm4234; hr4236 u1 a1 a0 u0 (R.symmF a2) (R.symmF u2)
  have c4417 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 _ => let u0 := hm4016; let u1 := hm4022; let u2 := hm4051; let u3 := hm4052; let u4 := hm4060; let u5 := hm4067; let u6 := hm4083; let u7 := hm4108; let u8 := hm4141; let u9 := hm4143; let u10 := hm4173; let u11 := hm4190; let u12 := hm4192; let u13 := hm4201; let u14 := hm4204; let u15 := hm4212; let u16 := hm4213; let u17 := hm4238; let u18 := R.transF1 (R.symm 13 19 a0) u14; let u19 := R.transF1 a0 u13; let u20 := R.transF1 (R.symm 13 19 a0) u10; let u21 := R.transF1 (R.symm 13 19 a0) u15; let u22 := r4_1 hr4119 u9 u20 u11 u21 u12; let u23 := of_f (fun u_h => c4298 u20 u_h u21); let u24 := R.transF2 u22 u4; let u25 := R.transF1 u23 u7; let u26 := R.symm 14 3 (r4_2 hr4062 u12 u24 (R.symmF u16) (R.symmF u18) (R.symmF u6)); let u27 := R.symm 11 8 (r4_2 hr3998 u15 (R.symmF u25) (R.symmF u1) (R.symmF u19) u5); let u28 := R.transF1 (R.symm 3 14 u26) u17; let u29 := R.transF1 (R.symm 8 11 u27) u2; let u30 := R.transF1 (R.symm 8 11 u27) u8; hr4000 u11 (R.symmF u30) (R.symmF u29) (R.symmF u0) (R.symmF u28) (R.symmF u3)
  have c4418 : R.eq 18 20 = true → False := fun a0 => let u0 := hm4009; let u1 := hm4022; let u2 := hm4039; let u3 := hm4051; let u4 := hm4060; let u5 := hm4079; let u6 := hm4083; let u7 := hm4108; let u8 := hm4109; let u9 := hm4143; let u10 := hm4165; let u11 := hm4192; let u12 := hm4200; let u13 := hm4201; let u14 := hm4204; let u15 := hm4212; let u16 := hm4234; let u17 := hm4238; let u18 := hm4253; let u19 := of_t (fun u_h => c4417 u_h a0); let u20 := R.transF1 (R.symm 18 20 a0) u6; let u21 := R.transF1 (R.symm 18 20 a0) u4; let u22 := of_f (fun u_h => c4377 u_h u21 u19); let u23 := R.transF1 (R.symm 4 19 u22) u12; let u24 := R.transF1 (R.symm 18 20 a0) u7; let u25 := R.symm 19 3 (r4_2 hr4021 u10 (R.symmF u19) (R.symmF u16) (R.symmF u20) (R.symmF u14)); let u26 := R.transF2 (R.symm 4 19 u22) (R.symmF u13); let u27 := R.symm 19 5 (r4_2 hr4011 u10 (R.symmF u19) (R.symmF u16) (R.symmF u24) (R.symmF u1)); let u28 := R.trans 3 19 5 u25 (R.symm 5 19 u27); let u29 := R.transF1 (R.symm 3 19 u25) u17; let u30 := of_f (fun u_h => c4383 u23 u_h u29); let u31 := R.transF2 (R.symm 1 16 u30) (R.symmF u0); let u32 := R.transF2 (R.symm 3 19 u25) (R.symmF u11); let u33 := R.transF2 u28 u32; let u34 := of_f (fun u_h => c4358 u33 u24 u_h); let u35 := R.transF1 (R.symm 9 20 u34) u2; let u36 := of_f (fun u_h => c4400 u_h u35 u19); let u37 := R.transF1 (R.symm 8 13 u36) u3; let u38 := R.transF2 (R.symm 8 13 u36) (R.symmF u15); let u39 := R.symm 11 3 (r4_1 hr4040 u15 (R.symmF u31) (R.symmF u14) (R.symmF u37) (R.symmF u17)); let u40 := r4_4 hr4014 u2 (R.symmF u26) u38 (R.symmF u5) u9; R.transC u39 (R.symm 9 11 u40) u8
  have c4419 : R.eq 8 20 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4016; let u1 := hm4039; let u2 := hm4051; let u3 := hm4067; let u4 := hm4069; let u5 := hm4083; let u6 := hm4123; let u7 := hm4128; let u8 := hm4141; let u9 := hm4192; let u10 := hm4201; let u11 := hm4213; let u12 := hm4234; let u13 := hm4238; let u14 := of_t (fun u_h => c4418 u_h); let u15 := R.transF1 (R.symm 8 20 a0) u2; let u16 := R.transF1 (R.symm 8 20 a0) u8; let u17 := R.transF2 (R.symm 8 20 a0) (R.symmF u7); let u18 := R.transF2 (R.symm 8 20 a0) (R.symmF u14); let u19 := R.transF2 (R.symm 8 20 a0) (R.symmF u12); let u20 := R.transF1 (R.symm 8 20 a0) (R.symmF u1); let u21 := R.transF1 (R.symm 8 20 a0) u3; let u22 := of_f (fun u_h => c4359 u_h u15 u16); let u23 := R.transF1 (R.symm 1 14 u22) (R.symmF u13); let u24 := r4_4 hr4066 (R.symmF u8) u17 u18 u6 u4; let u25 := of_f (fun u_h => c4272 u_h u19 a1); let u26 := of_f (fun u_h => c4358 u_h u21 u20); let u27 := R.transF1 u26 u23; let u28 := R.transF1 (R.symm 6 18 u24) (R.symmF u0); let u29 := R.symm 19 3 (r4_4 hr4062 u9 u28 (R.symmF u23) (R.symmF u11) (R.symmF u5)); R.transC u29 (R.symm 5 19 u25) u27
  have c4420 : R.eq 8 20 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4009; let u1 := hm4039; let u2 := hm4051; let u3 := hm4079; let u4 := hm4100; let u5 := hm4109; let u6 := hm4143; let u7 := hm4173; let u8 := hm4200; let u9 := hm4204; let u10 := hm4212; let u11 := hm4234; let u12 := hm4238; let u13 := hm4253; let u14 := of_f (fun u_h => c4400 u_h a0 a1); let u15 := R.transF1 (R.symm 8 13 u14) u2; let u16 := R.transF1 u14 u7; let u17 := R.transF2 (R.symm 8 13 u14) (R.symmF u10); let u18 := of_f (fun u_h => c4363 u16 u_h u17); let u19 := r4_4 hr4014 u1 (R.symmF u16) u17 (R.symmF u3) u6; let u20 := R.transF2 (R.symm 4 12 u18) u4; let u21 := R.transF1 (R.symm 9 11 u19) u5; let u22 := of_f (fun u_h => c4377 u_h u20 a1); let u23 := R.symm 11 1 (r4_2 hr4040 u10 (R.symmF u21) (R.symmF u9) (R.symmF u15) (R.symmF u12)); let u24 := R.transF1 (R.symm 4 19 u22) u8; let u25 := R.transF1 (R.symm 4 19 u22) (R.symmF u6); let u26 := R.transF2 (R.symm 1 11 u23) u25; let u27 := R.transF2 (R.symm 1 11 u23) u0; c4383 u24 u27 u26
  have c4421 : R.eq 13 19 = false → False := fun a0 => let u0 := of_t (fun u_h => c4419 u_h a0); c4420 u0 a0
  exact let u0 := hm4016; let u1 := hm4022; let u2 := hm4051; let u3 := hm4052; let u4 := hm4060; let u5 := hm4067; let u6 := hm4083; let u7 := hm4108; let u8 := hm4141; let u9 := hm4143; let u10 := hm4173; let u11 := hm4190; let u12 := hm4192; let u13 := hm4201; let u14 := hm4204; let u15 := hm4212; let u16 := hm4213; let u17 := hm4238; let u18 := of_f (fun u_h => c4421 u_h); let u19 := R.transF1 (R.symm 13 19 u18) u14; let u20 := R.transF1 u18 u13; let u21 := R.transF1 (R.symm 13 19 u18) u10; let u22 := R.transF1 (R.symm 13 19 u18) u15; let u23 := r4_1 hr4119 u9 u21 u11 u22 u12; let u24 := of_f (fun u_h => c4298 u21 u_h u22); let u25 := R.transF2 u23 u4; let u26 := R.transF1 u24 u7; let u27 := R.symm 14 3 (r4_2 hr4062 u12 u25 (R.symmF u16) (R.symmF u19) (R.symmF u6)); let u28 := R.symm 11 8 (r4_2 hr3998 u15 (R.symmF u26) (R.symmF u1) (R.symmF u20) u5); let u29 := R.transF1 (R.symm 3 14 u27) u17; let u30 := R.transF1 (R.symm 8 11 u28) u2; let u31 := R.transF1 (R.symm 8 11 u28) u8; hr4000 u11 (R.symmF u31) (R.symmF u30) (R.symmF u0) (R.symmF u29) (R.symmF u3)

theorem bad24_66 : ¬ PathGood 2 4 (codeToTourney 7 524802) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524802 c
  have hm3996 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4045 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4072 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm3995 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4010 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4062 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4041 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4078 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm3998 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4057 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4081 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm3992 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4016 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4031 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4004 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4034 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4024 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4056 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4006 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4042 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4061 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4074 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4032 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4070 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4022 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4082 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4055 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4065 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4013 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4063 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4030 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4067 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4053 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hr4005 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 1 = false → R.eq 7 0 = false → R.eq 7 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 4 1 0 2 rfl
  have hr4007 : R.eq 14 6 = false → R.eq 14 1 = false → R.eq 14 2 = false → R.eq 6 1 = false → R.eq 6 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 5 4 0 2 1 rfl
  have hr4018 : R.eq 9 7 = false → R.eq 9 0 = false → R.eq 9 1 = false → R.eq 7 0 = false → R.eq 7 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 3 4 1 0 2 rfl
  have hr4019 : R.eq 9 6 = false → R.eq 9 1 = false → R.eq 9 2 = false → R.eq 6 1 = false → R.eq 6 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 3 4 0 2 1 rfl
  have hr4026 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr4033 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr4036 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 5 3 4 2 1 rfl
  have hr4038 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 5 1 0 2 rfl
  have hr4039 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 2 = false → R.eq 19 17 = false → R.eq 19 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 5 4 6 2 1 rfl
  have hr4040 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 1 = false → R.eq 9 6 = false → R.eq 9 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 3 4 0 2 rfl
  have hr4049 : R.eq 19 18 = false → R.eq 19 5 = false → R.eq 19 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 6 3 2 1 rfl
  have hr4050 : R.eq 18 3 = false → R.eq 18 1 = false → R.eq 18 2 = false → R.eq 3 1 = false → R.eq 3 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 6 3 0 2 1 rfl
  have hr4058 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 5 4 0 2 rfl
  have hr4059 : R.eq 13 4 = false → R.eq 13 0 = false → R.eq 13 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 3 1 0 2 rfl
  have hr4060 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4084 : R.eq 9 19 = false → R.eq 9 17 = false → R.eq 9 2 = false → R.eq 19 17 = false → R.eq 19 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 3 4 6 2 1 rfl
  have hr4011 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 1 = false → R.eq 13 3 = false → R.eq 13 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 6 5 3 0 2 rfl
  have hr4037 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr4001 : R.eq 19 18 = false → R.eq 19 3 = false → R.eq 19 1 = false → R.eq 18 3 = false → R.eq 18 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 4 6 3 0 2 rfl
  have hr4009 : R.eq 9 19 = false → R.eq 9 20 = false → R.eq 9 11 = false → R.eq 19 20 = false → R.eq 19 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 3 4 6 5 1 rfl
  have hr4012 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 4 2 1 0 rfl
  have c4089 : R.eq 0 14 = false → R.eq 1 7 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4045; let u2 := hm4072; hr4005 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4090 : R.eq 1 14 = false → R.eq 2 6 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4010; let u2 := hm4062; hr4007 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4092 : R.eq 0 9 = false → R.eq 1 7 = false → R.eq 1 9 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4041; let u2 := hm4045; hr4018 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4093 : R.eq 1 9 = false → R.eq 2 6 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4062; let u2 := hm4078; hr4019 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4097 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4057; let u2 := hm4081; hr4026 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4100 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm4016; let u2 := hm4031; hr4033 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4102 : R.eq 2 9 = false → R.eq 2 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4016; let u2 := hm4034; hr4036 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4103 : R.eq 0 20 = false → R.eq 1 11 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4045; let u2 := hm4056; hr4038 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4104 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4042; let u2 := hm4061; hr4039 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4105 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4074; let u2 := hm4078; hr4040 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4110 : R.eq 2 18 = false → R.eq 2 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4057; let u2 := hm4070; hr4049 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4111 : R.eq 1 18 = false → R.eq 2 3 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4062; let u2 := hm4082; hr4050 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4115 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm3995; let u2 := hm4010; hr4058 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4116 : R.eq 0 13 = false → R.eq 1 4 = false → R.eq 1 13 = false → False := fun a0 a1 a2 => let u0 := hm4045; let u1 := hm4055; let u2 := hm4065; hr4059 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4117 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4061; let u2 := hm4070; hr4060 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4129 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4042; let u2 := hm4063; hr4084 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4136 : R.eq 2 13 = false → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm4013; let u1 := hm4022; let u2 := hm4030; let u3 := hm4032; let u4 := hm4045; let u5 := hm4055; let u6 := hm4057; let u7 := hm4062; let u8 := hm4065; let u9 := hm4067; let u10 := hm4081; let u11 := hm4082; let u12 := R.transF1 (R.symm 18 20 a1) u1; let u13 := R.transF1 (R.symm 18 20 a1) u0; let u14 := R.transF1 (R.symm 18 20 a1) u3; let u15 := of_f (fun u_h => c4097 a0 u_h u14); let u16 := R.transF1 (R.symm 2 20 u15) u2; let u17 := R.transF1 (R.symm 2 20 u15) u7; let u18 := R.symm 13 1 (r4_4 hr4011 (R.symmF u10) (R.symmF u12) (R.symmF u17) (R.symmF u9) (R.symmF u11)); let u19 := R.symm 13 0 (r4_4 hr4037 (R.symmF u10) (R.symmF u13) (R.symmF u16) (R.symmF u5) (R.symmF u8)); R.transC u19 (R.symm 1 13 u18) u4
  have c4137 : R.eq 18 20 = true → False := fun a0 => let u0 := hm4013; let u1 := hm4022; let u2 := hm4030; let u3 := hm4062; let u4 := hm4065; let u5 := hm4067; let u6 := hm4081; let u7 := hm4082; let u8 := of_f (fun u_h => c4136 u_h a0); let u9 := R.transF1 (R.symm 2 13 u8) u2; let u10 := R.transF1 (R.symm 2 13 u8) u3; let u11 := of_f (fun u_h => c4116 u9 u_h u10); let u12 := R.transF2 (R.symm 1 4 u11) u0; let u13 := R.transF1 (R.symm 18 20 a0) u12; let u14 := R.symm 20 3 (r4_1 hr4011 (R.symmF u6) (R.symmF u13) (R.symmF u5) (R.symmF u10) (R.symmF u7)); R.transC u14 (R.symm 18 20 a0) u1
  have c4138 : R.eq 8 20 = false → R.eq 2 20 = false → R.eq 8 13 = false → False := fun a0 a1 _ => let u0 := hm3995; let u1 := hm4030; let u2 := hm4034; let u3 := hm4041; let u4 := hm4045; let u5 := hm4053; let u6 := hm4057; let u7 := hm4062; let u8 := hm4063; let u9 := hm4070; let u10 := hm4072; let u11 := hm4074; let u12 := hm4078; let u13 := hm4081; let u14 := of_f (fun u_h => c4100 u_h a1 a0); let u15 := R.transF1 (R.symm 2 14 u14) u1; let u16 := R.transF1 (R.symm 2 14 u14) u7; let u17 := R.transF2 (R.symm 2 14 u14) (R.symmF u0); let u18 := of_f (fun u_h => c4089 u15 u_h u16); let u19 := R.transF2 (R.symm 1 7 u18) u3; let u20 := of_f (fun u_h => c4093 u19 u17 u_h); let u21 := R.transF2 (R.symm 2 9 u20) u8; let u22 := R.transF2 (R.symm 2 9 u20) u11; let u23 := R.transF2 (R.symm 2 9 u20) u2; let u24 := of_f (fun u_h => c4110 u22 u21 u_h); let u25 := of_f (fun u_h => c4097 u23 a1 u_h); R.transC (R.symm 5 19 u24) u25 u5
  have c4139 : R.eq 2 14 = true → R.eq 1 14 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4030; let u2 := hm4041; let u3 := hm4045; let u4 := hm4062; let u5 := hm4072; let u6 := hm4078; let u7 := R.transF1 (R.symm 2 14 a0) u1; let u8 := R.transF2 (R.symm 2 14 a0) (R.symmF u0); let u9 := of_f (fun u_h => c4089 u7 u_h a1); let u10 := of_f (fun u_h => c4093 u_h u8 a2); R.transC (R.symm 1 7 u9) u10 u2
  have c4140 : R.eq 1 14 = false → R.eq 1 4 = true → R.eq 2 9 = false → R.eq 2 18 = true → R.eq 8 20 = true → False := fun a0 a1 a2 a3 _ => let u0 := hm4013; let u1 := hm4042; let u2 := hm4053; let u3 := hm4061; let u4 := hm4070; let u5 := hm4074; let u6 := hm4078; let u7 := of_t (fun u_h => c4137 u_h); let u8 := of_t (fun u_h => c4139 u_h a0 a2); let u9 := R.transF2 (R.symm 1 4 a1) u0; let u10 := R.transF2 a1 a0; let u11 := R.transF2 (R.symm 2 18 a3) u4; let u12 := of_f (fun u_h => c4129 a2 u11 u_h); let u13 := of_f (fun u_h => c4104 u8 u11 u_h); let u14 := R.transF1 (R.symm 14 17 u13) a0; let u15 := R.transF1 u12 u14; let u16 := of_f (fun u_h => c4105 u15 u9 u_h); let u17 := R.transF2 (R.symm 6 18 u16) u7; let u18 := R.transF1 (R.symm 2 18 a3) (R.symmF u8); let u19 := of_f (fun u_h => c4117 u10 u_h u18); let u20 := of_f (fun u_h => c4115 a0 u_h u17); let u21 := R.transF2 (R.symm 4 19 u19) u2; R.transC (R.symm 1 4 a1) u20 u21
  have c4141 : R.eq 2 13 = true → R.eq 8 13 = false → False := fun a0 a1 => let u0 := hm3992; let u1 := hm4013; let u2 := hm4022; let u3 := hm4030; let u4 := hm4034; let u5 := hm4053; let u6 := hm4061; let u7 := hm4062; let u8 := hm4065; let u9 := hm4067; let u10 := hm4070; let u11 := hm4081; let u12 := hm4082; let u13 := R.transF1 (R.symm 2 13 a0) u3; let u14 := R.transF1 (R.symm 2 13 a0) u7; let u15 := R.transF2 (R.symm 2 13 a0) (R.symmF u9); let u16 := R.transF2 (R.symm 2 13 a0) u11; let u17 := R.transF2 (R.symm 2 13 a0) (R.symmF u4); let u18 := of_f (fun u_h => c4116 u13 u_h u14); let u19 := of_f (fun u_h => c4138 u_h u16 a1); let u20 := R.transF2 (R.symm 1 4 u18) u1; let u21 := of_f (fun u_h => c4111 u20 u15 u_h); let u22 := of_f (fun u_h => c4140 u_h u18 u17 u21 u19); let u23 := R.transF2 (R.symm 1 14 u22) u0; let u24 := R.transF2 (R.symm 1 14 u22) u6; let u25 := R.symm 20 3 (r4_1 hr4011 (R.symmF u11) (R.symmF u23) (R.symmF u9) (R.symmF u14) (R.symmF u12)); let u26 := R.symm 19 3 (r4_1 hr4001 (R.symmF u10) (R.symmF u24) (R.symmF u2) (R.symmF u20) (R.symmF u12)); R.transC (R.symm 3 19 u26) u25 u5
  have c4142 : R.eq 2 13 = false → R.eq 8 13 = false → False := fun a0 a1 => let u0 := hm3992; let u1 := hm4010; let u2 := hm4030; let u3 := hm4041; let u4 := hm4045; let u5 := hm4053; let u6 := hm4057; let u7 := hm4062; let u8 := hm4063; let u9 := hm4070; let u10 := hm4072; let u11 := hm4074; let u12 := hm4078; let u13 := hm4081; let u14 := of_f (fun u_h => c4102 u_h a0 a1); let u15 := R.transF1 (R.symm 2 9 u14) u2; let u16 := R.transF1 (R.symm 2 9 u14) u7; let u17 := R.transF2 (R.symm 2 9 u14) u8; let u18 := R.transF2 (R.symm 2 9 u14) (R.symmF u12); let u19 := R.transF2 (R.symm 2 9 u14) u11; let u20 := of_f (fun u_h => c4092 u15 u_h u16); let u21 := of_f (fun u_h => c4110 u19 u17 u_h); let u22 := R.transF2 (R.symm 1 7 u20) u10; let u23 := R.transF2 (R.symm 5 19 u21) u5; let u24 := of_f (fun u_h => c4090 u22 u18 u_h); let u25 := of_f (fun u_h => c4097 a0 u_h u23); R.transC (R.symm 2 14 u24) u25 u0
  have c4143 : R.eq 8 13 = false → False := fun a0 => let u0 := of_f (fun u_h => c4142 u_h a0); c4141 u0 a0
  have c4150 : R.eq 2 9 = true → R.eq 1 14 = false → False := fun a0 a1 => let u0 := hm3992; let u1 := hm4010; let u2 := hm4016; let u3 := hm4053; let u4 := hm4057; let u5 := hm4062; let u6 := hm4063; let u7 := hm4070; let u8 := hm4074; let u9 := hm4078; let u10 := hm4081; let u11 := of_f (fun u_h => c4143 u_h); let u12 := R.transF1 (R.symm 8 13 u11) u2; let u13 := R.transF2 (R.symm 2 9 a0) u6; let u14 := R.transF2 (R.symm 2 9 a0) (R.symmF u9); let u15 := of_f (fun u_h => c4090 a1 u14 u_h); let u16 := R.transF2 (R.symm 2 9 a0) u8; let u17 := R.transF2 (R.symm 2 14 u15) u0; let u18 := of_f (fun u_h => c4110 u16 u13 u_h); let u19 := of_f (fun u_h => c4097 u12 u17 u_h); R.transC (R.symm 5 19 u18) u19 u3
  have c4151 : R.eq 2 9 = false → R.eq 1 14 = false → False := fun a0 a1 => let u0 := hm4010; let u1 := hm4024; let u2 := hm4030; let u3 := hm4042; let u4 := hm4045; let u5 := hm4053; let u6 := hm4056; let u7 := hm4061; let u8 := hm4062; let u9 := hm4063; let u10 := hm4070; let u11 := hm4074; let u12 := hm4078; let u13 := hm4081; let u14 := of_t (fun u_h => c4137 u_h); let u15 := of_f (fun u_h => c4143 u_h); let u16 := R.transF2 (R.symm 8 13 u15) u13; let u17 := of_t (fun u_h => c4139 u_h a1 a0); let u18 := of_f (fun u_h => c4090 a1 u_h u17); let u19 := of_f (fun u_h => c4100 u17 u_h u16); let u20 := R.trans 6 2 20 (R.symm 2 6 u18) u19; let u21 := R.transF1 (R.symm 2 20 u19) u2; let u22 := R.transF1 (R.symm 2 20 u19) u8; let u23 := R.transF2 (R.symm 2 20 u19) (R.symmF u5); let u24 := R.transF1 (R.symm 2 20 u19) (R.symmF a0); let u25 := R.transF2 (R.symm 6 20 u20) (R.symmF u14); let u26 := of_f (fun u_h => c4103 u21 u_h u22); let u27 := of_f (fun u_h => c4104 u17 u23 u_h); let u28 := of_f (fun u_h => c4129 a0 u23 u_h); let u29 := R.transF2 u26 a1; let u30 := R.transF1 (R.symm 14 17 u27) a1; let u31 := R.transF1 (R.symm 14 17 u27) u29; let u32 := R.transF1 u28 u30; let u33 := R.transF2 (R.symm 9 17 u28) (R.symmF u31); let u34 := of_f (fun u_h => c4105 u32 u_h u25); let u35 := R.symm 19 11 (r4_4 hr4009 u9 u24 u33 u5 (R.symmF u1)); let u36 := R.transF2 (R.symm 1 18 u34) u10; R.transC u26 u35 u36
  have c4152 : R.eq 1 14 = false → False := fun a0 => let u0 := of_t (fun u_h => c4150 u_h a0); c4151 u0 a0
  exact let u0 := hm3992; let u1 := hm4004; let u2 := hm4016; let u3 := hm4022; let u4 := hm4030; let u5 := hm4031; let u6 := hm4041; let u7 := hm4045; let u8 := hm4053; let u9 := hm4061; let u10 := hm4062; let u11 := hm4067; let u12 := hm4070; let u13 := hm4072; let u14 := hm4074; let u15 := hm4081; let u16 := hm4082; let u17 := of_f (fun u_h => c4143 u_h); let u18 := R.transF2 u17 u5; let u19 := of_f (fun u_h => c4152 u_h); let u20 := R.transF1 (R.symm 1 14 u19) u7; let u21 := R.transF1 (R.symm 1 14 u19) (R.symmF u10); let u22 := R.transF2 (R.symm 1 14 u19) u0; let u23 := R.transF2 (R.symm 1 14 u19) (R.symmF u13); let u24 := R.transF2 (R.symm 1 14 u19) u9; let u25 := R.transF2 (R.symm 1 14 u19) (R.symmF u18); let u26 := R.symm 8 0 (r4_4 hr4012 (R.symmF u5) (R.symmF u21) (R.symmF u20) (R.symmF u2) (R.symmF u4)); let u27 := R.symm 20 3 (r4_1 hr4011 (R.symmF u15) (R.symmF u22) (R.symmF u11) (R.symmF u25) (R.symmF u16)); let u28 := R.transF2 (R.symm 0 8 u26) u1; let u29 := R.transF2 (R.symm 3 20 u27) (R.symmF u8); let u30 := of_f (fun u_h => c4092 u28 u23 u_h); let u31 := R.symm 18 1 (r4_4 hr4001 (R.symmF u12) (R.symmF u29) (R.symmF u24) (R.symmF u3) (R.symmF u16)); R.transC (R.symm 1 9 u30) u31 u14

theorem bad24_67 : ¬ PathGood 2 4 (codeToTourney 7 524817) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524817 c
  have hm3993 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm3998 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4116 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4002 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4021 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4043 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4001 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4080 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4110 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4005 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4063 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4067 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm3992 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4032 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4066 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4016 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4052 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4012 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4050 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4062 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4010 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4100 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4039 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4097 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4076 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4020 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4099 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4071 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4027 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4083 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4029 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4045 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4068 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4082 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4086 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4089 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4098 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4109 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4102 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hr4018 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 5 4 0 1 rfl
  have hr4022 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 4 = false → R.eq 8 2 = false → R.eq 8 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 5 4 2 1 3 rfl
  have hr4037 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr4049 : R.eq 19 17 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 6 2 0 1 rfl
  have hr4073 : R.eq 20 11 = false → R.eq 20 4 = false → R.eq 20 3 = false → R.eq 11 4 = false → R.eq 11 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 6 5 1 3 0 rfl
  have hr4079 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 4 2 0 1 rfl
  have hr4081 : R.eq 20 11 = false → R.eq 20 4 = false → R.eq 20 5 = false → R.eq 11 4 = false → R.eq 11 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 6 5 1 3 2 rfl
  have hr4085 : R.eq 19 17 = false → R.eq 19 2 = false → R.eq 19 4 = false → R.eq 17 2 = false → R.eq 17 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 4 6 2 1 3 rfl
  have hr4088 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 7 = false → R.eq 13 9 = false → R.eq 13 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 6 5 3 4 1 rfl
  have hr4092 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 3 4 2 0 rfl
  have hr4096 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4105 : R.eq 19 20 = false → R.eq 19 11 = false → R.eq 19 4 = false → R.eq 20 11 = false → R.eq 20 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 4 6 5 1 3 rfl
  have hr4106 : R.eq 14 7 = false → R.eq 14 4 = false → R.eq 14 3 = false → R.eq 7 4 = false → R.eq 7 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 5 4 1 3 0 rfl
  have hr4108 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 4 = false → R.eq 12 2 = false → R.eq 12 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 5 2 1 3 rfl
  have hr4122 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 4 = false → R.eq 14 7 = false → R.eq 14 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 6 5 4 1 3 rfl
  have hr4124 : R.eq 2 4 = false → R.eq 2 9 = false → R.eq 2 19 = false → R.eq 4 9 = false → R.eq 4 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 1 3 4 6 rfl
  have hr4007 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have hr4019 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr3995 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4042 : R.eq 11 4 = false → R.eq 11 5 = false → R.eq 11 1 = false → R.eq 4 5 = false → R.eq 4 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 1 3 2 0 rfl
  have hr4025 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 0 = false → R.eq 9 6 = false → R.eq 9 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 3 4 0 1 rfl
  have hr4004 : R.eq 14 7 = false → R.eq 14 4 = false → R.eq 14 5 = false → R.eq 7 4 = false → R.eq 7 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 5 4 1 3 2 rfl
  have c4128 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm3998; let u2 := hm4116; hr4018 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4129 : R.eq 2 14 = false → R.eq 4 8 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4021; let u2 := hm4043; hr4022 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4136 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4080; let u2 := hm4110; hr4037 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4144 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4063; let u2 := hm4067; hr4049 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4159 : R.eq 3 11 = false → R.eq 3 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm4032; let u2 := hm4066; hr4073 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4164 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4043; let u2 := hm4067; hr4079 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4165 : R.eq 4 20 = false → R.eq 5 11 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4052; let u2 := hm4066; hr4081 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4167 : R.eq 2 19 = false → R.eq 4 17 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4012; let u2 := hm4063; hr4085 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4169 : R.eq 7 13 = false → R.eq 7 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4062; let u2 := hm4110; hr4088 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4172 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4016; let u2 := hm4100; hr4092 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4176 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4067; let u2 := hm4097; hr4096 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4179 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4066; let u2 := hm4076; hr4105 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4180 : R.eq 3 7 = false → R.eq 3 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm4020; let u2 := hm4099; hr4106 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4182 : R.eq 2 20 = false → R.eq 4 12 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4039; let u2 := hm4071; hr4108 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4193 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4020; let u2 := hm4099; hr4122 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4195 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4027; let u2 := hm4083; hr4124 u0 a0 a1 u1 a2 u2
  have c4196 : R.eq 13 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4001; let u1 := hm4029; let u2 := hm4043; let u3 := hm4045; let u4 := hm4052; let u5 := hm4068; let u6 := hm4080; let u7 := hm4082; let u8 := hm4086; let u9 := hm4089; let u10 := hm4098; let u11 := hm4109; let u12 := R.transF1 (R.symm 13 19 a0) u9; let u13 := R.transF1 (R.symm 13 19 a0) u0; let u14 := R.symm 14 5 (r4_2 hr4007 u7 a1 (R.symmF u10) (R.symmF u13) (R.symmF u3)); let u15 := R.symm 14 3 (r4_2 hr4019 u7 a1 (R.symmF u10) (R.symmF u12) (R.symmF u1)); let u16 := R.transF1 (R.symm 5 14 u14) u11; let u17 := R.transF1 (R.symm 5 14 u14) u6; let u18 := R.transF1 (R.symm 5 14 u14) u4; let u19 := R.transF1 (R.symm 3 14 u15) u5; let u20 := of_f (fun u_h => c4164 u_h u19 u16); let u21 := of_f (fun u_h => c4129 u17 u_h u18); R.transC u20 (R.symm 4 8 u21) u8
  have c4197 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3993; let u1 := hm4001; let u2 := hm4045; let u3 := hm4050; let u4 := hm4052; let u5 := hm4063; let u6 := hm4067; let u7 := hm4076; let u8 := hm4080; let u9 := hm4082; let u10 := hm4086; let u11 := hm4102; let u12 := hm4109; let u13 := hm4110; let u14 := hm4116; let u15 := R.transF1 a0 u0; let u16 := of_t (fun u_h => c4196 u_h u15); let u17 := R.transF1 (R.symm 18 20 a0) u2; let u18 := R.symm 19 5 (r4_2 hr3995 u7 (R.symmF u16) (R.symmF u13) (R.symmF u17) (R.symmF u1)); let u19 := R.transF1 (R.symm 5 19 u18) u12; let u20 := R.transF1 (R.symm 5 19 u18) u8; let u21 := R.transF1 (R.symm 5 19 u18) u4; let u22 := of_f (fun u_h => c4167 u20 u_h u21); let u23 := of_f (fun u_h => c4195 u_h u20 u21); let u24 := R.transF1 (R.symm 4 17 u22) u10; let u25 := R.transF2 (R.symm 2 9 u23) u3; let u26 := R.transF2 (R.symm 2 9 u23) (R.symmF u11); let u27 := of_f (fun u_h => c4144 u24 u_h u19); let u28 := of_f (fun u_h => c4136 u25 u_h u17); let u29 := R.transF2 (R.symm 0 19 u27) u7; let u30 := R.transF2 (R.symm 0 19 u27) (R.symmF u9); let u31 := R.transF1 (R.symm 2 20 u28) (R.symmF u26); c4128 u30 u29 u31
  have c4198 : R.eq 5 19 = true → False := fun a0 => let u0 := hm4050; let u1 := hm4052; let u2 := hm4063; let u3 := hm4067; let u4 := hm4076; let u5 := hm4080; let u6 := hm4082; let u7 := hm4086; let u8 := hm4102; let u9 := hm4109; let u10 := hm4110; let u11 := hm4116; let u12 := R.transF2 (R.symm 5 19 a0) u4; let u13 := R.transF1 (R.symm 5 19 a0) u9; let u14 := R.transF1 (R.symm 5 19 a0) u5; let u15 := R.transF1 (R.symm 5 19 a0) u1; let u16 := of_f (fun u_h => c4167 u14 u_h u15); let u17 := of_f (fun u_h => c4195 u_h u14 u15); let u18 := R.transF1 (R.symm 4 17 u16) u7; let u19 := R.transF2 (R.symm 2 9 u17) u0; let u20 := R.transF2 (R.symm 2 9 u17) (R.symmF u8); let u21 := of_f (fun u_h => c4144 u18 u_h u13); let u22 := of_f (fun u_h => c4136 u19 u_h u12); let u23 := R.transF2 (R.symm 0 19 u21) u4; let u24 := R.transF2 (R.symm 0 19 u21) (R.symmF u6); let u25 := R.transF1 (R.symm 2 20 u22) (R.symmF u20); c4128 u24 u23 u25
  have c4199 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3993; let u1 := hm4001; let u2 := hm4045; let u3 := hm4076; let u4 := hm4082; let u5 := hm4098; let u6 := hm4110; let u7 := of_t (fun u_h => c4198 u_h); let u8 := of_t (fun u_h => c4196 u_h a0); let u9 := R.symm 14 5 (r4_2 hr4007 u4 a0 (R.symmF u5) (R.symmF u7) (R.symmF u2)); let u10 := R.symm 20 5 (r4_4 hr3995 u3 (R.symmF u8) (R.symmF u7) (R.symmF u6) (R.symmF u1)); R.transC (R.symm 5 14 u9) u10 u0
  have c4206 : R.eq 5 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4029; let u2 := hm4032; let u3 := hm4043; let u4 := hm4052; let u5 := hm4066; let u6 := hm4067; let u7 := hm4068; let u8 := hm4080; let u9 := hm4086; let u10 := hm4097; let u11 := hm4100; let u12 := hm4102; let u13 := hm4109; let u14 := hm4116; let u15 := of_t (fun u_h => c4197 u_h); let u16 := of_f (fun u_h => c4199 u_h); let u17 := R.transF1 (R.symm 14 18 u16) u0; let u18 := R.transF1 (R.symm 14 18 u16) u3; let u19 := R.transF1 (R.symm 5 20 a0) u13; let u20 := R.transF1 (R.symm 5 20 a0) u8; let u21 := R.transF1 (R.symm 5 20 a0) u4; let u22 := R.transF2 (R.symm 5 20 a0) (R.symmF u2); let u23 := of_f (fun u_h => c4182 u20 u_h u21); let u24 := R.transF1 (R.symm 4 12 u23) u9; let u25 := R.transF1 u23 u10; let u26 := of_f (fun u_h => c4176 u24 u_h u19); let u27 := R.symm 11 1 (r4_2 hr4042 (R.symmF u5) (R.symmF u22) u4 (R.symmF u25) (R.symmF u13)); let u28 := R.transF1 (R.symm 0 20 u26) (R.symmF u7); let u29 := R.transF2 (R.symm 0 20 u26) (R.symmF u15); let u30 := of_f (fun u_h => c4159 u_h u28 u21); let u31 := R.symm 9 0 (r4_4 hr4025 (R.symmF u11) (R.symmF u17) (R.symmF u29) (R.symmF u12) (R.symmF u14)); let u32 := R.trans 1 11 3 u27 (R.symm 3 11 u30); let u33 := R.transF1 (R.symm 0 9 u31) (R.symmF u6); let u34 := R.transF2 (R.symm 1 3 u32) u1; c4172 u33 u34 u18
  have c4214 : R.eq 4 14 = false → False := fun a0 => let u0 := hm4020; let u1 := hm4027; let u2 := hm4029; let u3 := hm4045; let u4 := hm4052; let u5 := hm4089; let u6 := hm4099; let u7 := hm4110; let u8 := of_f (fun u_h => c4199 u_h); let u9 := R.transF1 u8 u2; let u10 := R.transF1 u8 u3; let u11 := of_t (fun u_h => c4206 u_h); let u12 := of_f (fun u_h => c4180 u_h u9 a0); let u13 := R.symm 7 5 (r4_4 hr4004 (R.symmF u6) (R.symmF a0) (R.symmF u10) (R.symmF u0) u4); let u14 := R.transF2 u12 u5; let u15 := R.transF2 u13 u11; let u16 := of_f (fun u_h => c4169 u14 u15 u_h); let u17 := of_f (fun u_h => c4193 a0 u_h u15); R.transC u17 (R.symm 9 20 u16) u1
  exact let u0 := hm3993; let u1 := hm4082; let u2 := of_t (fun u_h => c4198 u_h); let u3 := of_t (fun u_h => c4206 u_h); let u4 := of_f (fun u_h => c4214 u_h); let u5 := R.transF2 (R.symm 4 14 u4) u0; let u6 := R.transF2 (R.symm 4 14 u4) u1; let u7 := of_f (fun u_h => c4165 u5 u_h u3); let u8 := of_f (fun u_h => c4179 u6 u5 u_h); R.transC u7 u8 u2

theorem bad24_68 : ¬ PathGood 2 4 (codeToTourney 7 526849) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 526849 c
  have hm4024 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4083 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4108 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4110 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4126 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4057 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4058 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4103 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4078 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4128 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4130 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4020 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4084 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4065 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4112 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4124 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4092 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4096 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4139 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4014 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4027 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4005 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4079 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm3994 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4002 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4037 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4085 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4097 : R.eq 0 11 = false := hm2_of hnomono 0 1 5 rfl
  have hm4117 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4138 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm3995 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4000 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4015 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4127 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4131 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4143 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hr4081 : R.eq 11 14 = false → R.eq 11 19 = false → R.eq 11 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 1 5 4 6 3 rfl
  have hr4064 : R.eq 4 11 = false → R.eq 4 14 = false → R.eq 4 19 = false → R.eq 11 14 = false → R.eq 11 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 1 5 4 6 rfl
  have hr4062 : R.eq 4 11 = false → R.eq 4 14 = false → R.eq 4 8 = false → R.eq 11 14 = false → R.eq 11 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 1 5 4 2 rfl
  have hr4089 : R.eq 19 18 = false → R.eq 19 5 = false → R.eq 19 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 6 3 2 1 rfl
  have hr4094 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 11 = false → R.eq 9 7 = false → R.eq 9 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 6 3 4 1 5 rfl
  have hr4107 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4104 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 4 2 0 1 rfl
  have hr4109 : R.eq 11 13 = false → R.eq 11 9 = false → R.eq 11 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 1 5 3 4 6 rfl
  have hr4119 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4136 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 3 4 2 1 rfl
  have hr4141 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 1 = false → R.eq 19 17 = false → R.eq 19 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 5 4 6 2 0 rfl
  have hr4026 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4011 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have hr3992 : R.eq 19 18 = false → R.eq 19 3 = false → R.eq 19 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 4 6 3 0 1 rfl
  have hr4032 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 0 = false → R.eq 9 6 = false → R.eq 9 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 3 4 0 1 rfl
  have c4170 : R.eq 4 19 = false → R.eq 11 18 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4083; let u2 := hm4108; let u3 := hm4110; let u4 := hm4126; let u5 := r4_4 hr4081 u2 a2 a1 u3 (R.symmF u4); let u6 := R.transF1 u5 u0; hr4064 u1 u6 a0 u2 a2 u3
  have c4176 : R.eq 4 8 = false → R.eq 4 14 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4057; let u1 := hm4083; let u2 := hm4108; hr4062 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4191 : R.eq 2 18 = false → R.eq 2 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4058; let u1 := hm4103; let u2 := hm4126; hr4089 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4194 : R.eq 7 18 = false → R.eq 9 11 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm4078; let u1 := hm4128; let u2 := hm4130; hr4094 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4198 : R.eq 4 14 = false → R.eq 11 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4083; let u2 := hm4108; let u3 := hm4110; let u4 := hm4126; let u5 := r4_1 hr4081 u2 a1 u3 a2 (R.symmF u4); let u6 := R.transF1 (R.symm 11 19 u5) u1; hr4107 u3 a2 (R.symmF a0) (R.symmF u4) (R.symmF u6) (R.symmF u0)
  have c4201 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4057; let u2 := hm4084; hr4104 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4205 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4065; let u1 := hm4112; let u2 := hm4124; hr4109 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4212 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4092; let u1 := hm4096; let u2 := hm4139; hr4119 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4221 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4027; let u2 := hm4128; hr4136 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4224 : R.eq 1 14 = false → R.eq 1 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4079; let u2 := hm4110; hr4141 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4229 : R.eq 13 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3994; let u1 := hm4002; let u2 := hm4027; let u3 := hm4037; let u4 := hm4058; let u5 := hm4083; let u6 := hm4085; let u7 := hm4096; let u8 := hm4097; let u9 := hm4103; let u10 := hm4110; let u11 := hm4117; let u12 := hm4124; let u13 := hm4126; let u14 := hm4138; let u15 := R.transF1 (R.symm 13 19 a0) u11; let u16 := R.transF1 (R.symm 13 19 a0) u7; let u17 := R.transF1 (R.symm 13 19 a0) u1; let u18 := R.transF1 (R.symm 13 19 a0) u12; let u19 := of_f (fun u_h => c4170 u16 u_h u18); let u20 := R.symm 14 3 (r4_2 hr4026 u10 a1 (R.symmF u13) (R.symmF u15) (R.symmF u3)); let u21 := R.symm 14 5 (r4_2 hr4011 u10 a1 (R.symmF u13) (R.symmF u17) (R.symmF u4)); let u22 := R.transF1 (R.symm 11 18 u19) u8; let u23 := R.transF1 (R.symm 11 18 u19) u0; let u24 := R.transF1 (R.symm 3 14 u20) u6; let u25 := R.transF1 (R.symm 5 14 u21) u14; let u26 := R.symm 19 0 (r4_2 hr3992 (R.symmF u13) (R.symmF u15) (R.symmF u3) (R.symmF u22) (R.symmF u6)); let u27 := of_f (fun u_h => c4191 u23 u_h u17); let u28 := of_f (fun u_h => c4201 u_h u24 u25); let u29 := R.trans 0 19 2 u26 (R.symm 2 19 u27); R.transC (R.symm 0 2 u29) u28 u2
  have c4231 : R.eq 11 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4108; let u1 := hm4110; let u2 := hm4112; let u3 := hm4124; let u4 := hm4126; let u5 := hm4128; let u6 := of_t (fun u_h => c4229 u_h a1); let u7 := of_f (fun u_h => c4205 u_h a0 u6); let u8 := r4_2 hr4081 u0 a0 u1 a1 (R.symmF u4); R.transC u7 u8 u5
  have c4232 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3995; let u1 := hm4083; let u2 := hm4108; let u3 := hm4126; let u4 := hm4139; let u5 := of_t (fun u_h => c4229 u_h a0); let u6 := of_f (fun u_h => c4231 u_h a0); let u7 := R.transF2 (R.symm 11 19 u6) (R.symmF u3); let u8 := R.transF1 (R.symm 11 19 u6) u1; let u9 := of_f (fun u_h => c4198 u_h u7 a0); let u10 := of_f (fun u_h => c4212 u8 u_h u5); R.transC (R.symm 4 14 u9) u10 u0
  exact let u0 := hm3994; let u1 := hm4000; let u2 := hm4014; let u3 := hm4015; let u4 := hm4020; let u5 := hm4024; let u6 := hm4057; let u7 := hm4083; let u8 := hm4084; let u9 := hm4097; let u10 := hm4108; let u11 := hm4112; let u12 := hm4126; let u13 := hm4127; let u14 := hm4128; let u15 := hm4130; let u16 := hm4131; let u17 := hm4143; let u18 := of_f (fun u_h => c4232 u_h); let u19 := R.transF1 (R.symm 14 18 u18) u1; let u20 := R.transF1 (R.symm 14 18 u18) u6; let u21 := R.transF1 u18 u5; let u22 := R.transF1 (R.symm 14 18 u18) u13; let u23 := R.transF1 (R.symm 14 18 u18) u10; let u24 := of_f (fun u_h => c4194 u22 u_h u23); let u25 := R.transF1 u24 u9; let u26 := R.transF2 u24 u11; let u27 := R.transF1 u24 u0; let u28 := R.transF1 (R.symm 9 11 u24) u2; let u29 := R.symm 18 0 (r4_2 hr4032 (R.symmF u14) (R.symmF u19) (R.symmF u16) (R.symmF u25) (R.symmF u17)); let u30 := of_f (fun u_h => c4170 u_h u23 u26); let u31 := of_f (fun u_h => c4221 u27 u_h u20); let u32 := of_f (fun u_h => c4176 u_h u21 u28); let u33 := R.transF1 (R.symm 0 18 u29) (R.symmF u8); let u34 := R.transF1 (R.symm 2 18 u31) (R.symmF u3); let u35 := R.transF1 u32 u4; let u36 := R.transF1 u18 u33; let u37 := R.transF2 (R.symm 14 18 u18) (R.symmF u34); let u38 := R.transF1 (R.symm 4 19 u30) u35; c4224 u36 u38 u37

theorem bad24_69 : ¬ PathGood 2 4 (codeToTourney 7 524837) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524837 c
  have hm3996 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4045 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4104 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4004 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4066 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4068 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4008 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4015 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4041 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4060 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4083 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4003 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4080 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4115 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4038 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4101 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4069 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4096 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4009 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4022 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4075 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4090 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4112 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4017 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4052 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4102 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4105 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4029 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm3999 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4042 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4065 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4089 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4108 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4118 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hr4014 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 5 4 1 2 rfl
  have hr4050 : R.eq 19 17 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 6 2 0 1 rfl
  have hr4062 : R.eq 9 8 = false → R.eq 9 1 = false → R.eq 9 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 3 4 2 0 1 rfl
  have hr4088 : R.eq 0 2 = false → R.eq 0 5 = false → R.eq 0 9 = false → R.eq 2 5 = false → R.eq 2 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 0 1 2 3 4 rfl
  have hr4091 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4100 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4117 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 5 3 0 1 rfl
  have hr3998 : R.eq 19 18 = false → R.eq 19 4 = false → R.eq 19 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 4 6 3 1 2 rfl
  have hr3991 : R.eq 19 18 = false → R.eq 19 3 = false → R.eq 19 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 4 6 3 0 1 rfl
  have hr3992 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr4048 : R.eq 12 5 = false → R.eq 12 9 = false → R.eq 12 6 = false → R.eq 5 9 = false → R.eq 5 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 5 2 3 4 0 rfl
  have c4127 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4045; let u2 := hm4104; hr4014 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4144 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4066; let u2 := hm4068; hr4050 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4151 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 1 9 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4015; let u2 := hm4068; hr4062 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4168 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm4041; let u1 := hm4060; let u2 := hm4083; hr4088 u0 a0 a1 u2 a2 u1
  have c4169 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4080; let u2 := hm4115; hr4091 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4177 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4068; let u2 := hm4101; hr4100 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4186 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4069; let u1 := hm4096; let u2 := hm4115; hr4117 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4191 : R.eq 0 9 = false → R.eq 2 9 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4022; let u2 := hm4066; let u3 := hm4068; let u4 := hm4075; let u5 := hm4090; let u6 := hm4101; let u7 := hm4112; let u8 := of_f (fun u_h => c4168 u_h a0 a1); let u9 := R.transF2 (R.symm 0 5 u8) u0; let u10 := R.transF2 (R.symm 0 5 u8) u7; let u11 := R.transF2 (R.symm 0 5 u8) u1; let u12 := of_f (fun u_h => c4151 u11 a0 u_h); let u13 := R.transF2 (R.symm 1 9 u12) a2; let u14 := of_f (fun u_h => c4177 u10 u_h u13); let u15 := R.transF2 (R.symm 1 9 u12) u5; let u16 := R.transF2 (R.symm 0 20 u14) (R.symmF u4); c4144 u9 u16 u15
  have c4194 : R.eq 2 9 = true → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4003; let u1 := hm4017; let u2 := hm4052; let u3 := hm4075; let u4 := hm4090; let u5 := hm4102; let u6 := hm4105; let u7 := hm4115; let u8 := R.transF2 (R.symm 2 9 a0) u4; let u9 := R.transF2 (R.symm 2 9 a0) u6; let u10 := R.transF2 (R.symm 2 9 a0) u2; let u11 := R.transF2 (R.symm 2 9 a0) a1; let u12 := R.symm 19 4 (r4_1 hr3998 (R.symmF u5) (R.symmF u8) (R.symmF u1) (R.symmF u9) (R.symmF u0)); let u13 := of_f (fun u_h => c4169 u10 u11 u_h); R.transC (R.symm 4 19 u12) u13 u3
  have c4195 : R.eq 2 9 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4029; let u1 := hm4052; let u2 := hm4069; let u3 := hm4075; let u4 := hm4090; let u5 := hm4102; let u6 := hm4105; let u7 := of_f (fun u_h => c4191 u_h a0 a1); let u8 := R.transF2 (R.symm 0 9 u7) a1; let u9 := R.transF2 (R.symm 0 9 u7) u4; let u10 := R.transF2 (R.symm 0 9 u7) u6; let u11 := R.transF2 (R.symm 0 9 u7) u1; let u12 := R.symm 19 3 (r4_1 hr3991 (R.symmF u5) (R.symmF u9) (R.symmF u0) (R.symmF u10) (R.symmF u2)); let u13 := of_f (fun u_h => c4186 u11 u8 u_h); R.transC (R.symm 3 19 u12) u13 u3
  have c4196 : R.eq 9 20 = false → False := fun a0 => let u0 := of_t (fun u_h => c4194 u_h a0); c4195 u0 a0
  exact let u0 := hm3996; let u1 := hm3999; let u2 := hm4008; let u3 := hm4022; let u4 := hm4038; let u5 := hm4041; let u6 := hm4042; let u7 := hm4045; let u8 := hm4060; let u9 := hm4065; let u10 := hm4083; let u11 := hm4089; let u12 := hm4101; let u13 := hm4104; let u14 := hm4108; let u15 := hm4112; let u16 := hm4118; let u17 := of_f (fun u_h => c4196 u_h); let u18 := R.transF2 (R.symm 9 20 u17) (R.symmF u4); let u19 := R.transF1 (R.symm 9 20 u17) u2; let u20 := R.transF1 (R.symm 9 20 u17) u9; let u21 := R.transF1 (R.symm 9 20 u17) u8; let u22 := R.symm 14 5 (r4_4 hr3992 (R.symmF u0) (R.symmF u19) (R.symmF u21) (R.symmF u6) (R.symmF u3)); let u23 := R.transF2 (R.symm 5 14 u22) (R.symmF u1); let u24 := R.transF1 (R.symm 5 14 u22) u10; let u25 := R.symm 12 6 (r4_2 hr4048 (R.symmF u15) (R.symmF u18) u8 u23 (R.symmF u14)); let u26 := of_f (fun u_h => c4127 u24 u_h u20); let u27 := R.transF1 (R.symm 6 12 u25) u16; let u28 := R.transF1 (R.symm 2 20 u26) u5; let u29 := R.transF1 (R.symm 2 20 u26) u11; c4177 u27 u28 u29

theorem bad24_70 : ¬ PathGood 2 4 (codeToTourney 7 524844) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524844 c
  have hm4010 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4082 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4115 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4053 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4072 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4126 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4003 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4028 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4057 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4085 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4112 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm3997 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4048 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4093 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4099 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4047 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4142 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4098 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm3999 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm4004 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4075 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4060 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4077 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4117 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4031 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4097 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4113 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4013 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4090 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4129 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4020 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4091 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4009 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4024 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4058 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm4046 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4015 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4078 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4130 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4021 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4069 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4102 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4067 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4121 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4035 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hr4036 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 3 = false → R.eq 7 0 = false → R.eq 7 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 5 4 1 0 3 rfl
  have hr4055 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 9 = false → R.eq 12 5 = false → R.eq 12 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 6 5 2 3 4 rfl
  have hr4056 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4061 : R.eq 19 20 = false → R.eq 19 12 = false → R.eq 19 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 4 6 5 2 0 rfl
  have hr4074 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 5 = false → R.eq 11 2 = false → R.eq 11 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 6 5 1 2 3 rfl
  have hr4076 : R.eq 2 5 = false → R.eq 2 9 = false → R.eq 2 19 = false → R.eq 5 9 = false → R.eq 5 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 1 2 3 4 6 rfl
  have hr4087 : R.eq 19 16 = false → R.eq 19 0 = false → R.eq 19 3 = false → R.eq 16 0 = false → R.eq 16 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 4 6 1 0 3 rfl
  have hr4088 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 1 = false → R.eq 11 2 = false → R.eq 11 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 5 1 2 0 rfl
  have hr4092 : R.eq 20 10 = false → R.eq 20 3 = false → R.eq 20 4 = false → R.eq 10 3 = false → R.eq 10 4 = false → R.eq 3 4 = false → False := hr4_of hnorain 6 5 0 3 1 rfl
  have hr4094 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 3 4 1 2 rfl
  have hr4095 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4100 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4107 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 3 4 2 0 rfl
  have hr4108 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 3 = false → R.eq 11 0 = false → R.eq 11 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 6 5 1 0 3 rfl
  have hr4114 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 5 4 1 2 0 rfl
  have hr4116 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 3 = false → R.eq 14 6 = false → R.eq 14 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 6 5 4 0 3 rfl
  have hr4123 : R.eq 10 3 = false → R.eq 10 9 = false → R.eq 10 19 = false → R.eq 3 9 = false → R.eq 3 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 5 0 3 4 6 rfl
  have hr4125 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 5 = false → R.eq 7 2 = false → R.eq 7 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 5 4 1 2 3 rfl
  have hr4127 : R.eq 19 16 = false → R.eq 19 2 = false → R.eq 19 5 = false → R.eq 16 2 = false → R.eq 16 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 4 6 1 2 3 rfl
  have hr4132 : R.eq 19 17 = false → R.eq 19 1 = false → R.eq 19 3 = false → R.eq 17 1 = false → R.eq 17 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 4 6 2 0 3 rfl
  have hr4005 : R.eq 19 18 = false → R.eq 19 4 = false → R.eq 19 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 4 6 3 1 2 rfl
  have c4153 : R.eq 0 14 = false → R.eq 3 7 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4082; let u2 := hm4115; hr4036 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4163 : R.eq 5 20 = false → R.eq 9 12 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4072; let u2 := hm4126; hr4055 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4164 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4028; let u2 := hm4057; hr4056 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4166 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4085; let u2 := hm4112; hr4061 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4173 : R.eq 2 20 = false → R.eq 5 11 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4048; let u2 := hm4093; hr4074 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4174 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4072; let u1 := hm4093; let u2 := hm4099; hr4076 u1 a0 a1 u0 a2 u2
  have c4181 : R.eq 0 19 = false → R.eq 3 16 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4082; let u2 := hm4142; hr4087 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4182 : R.eq 1 11 = false → R.eq 1 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4048; let u2 := hm4098; hr4088 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4184 : R.eq 3 20 = false → R.eq 4 10 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4004; let u2 := hm4075; hr4092 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4185 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4060; let u1 := hm4077; let u2 := hm4117; hr4094 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4186 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4031; let u1 := hm4097; let u2 := hm4113; hr4095 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4188 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4090; let u2 := hm4129; hr4100 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4194 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4028; let u2 := hm4117; hr4107 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4195 : R.eq 0 20 = false → R.eq 3 11 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4048; let u1 := hm4082; let u2 := hm4091; hr4108 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4199 : R.eq 1 7 = false → R.eq 1 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm4060; let u1 := hm4098; let u2 := hm4115; hr4114 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4200 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4009; let u2 := hm4024; hr4116 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4205 : R.eq 3 19 = false → R.eq 9 10 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4058; let u1 := hm4075; let u2 := hm4099; hr4123 (R.symmF u1) (R.symmF a1) a2 u0 a0 u2
  have c4207 : R.eq 2 14 = false → R.eq 5 7 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4060; let u1 := hm4093; let u2 := hm4115; hr4125 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4208 : R.eq 2 19 = false → R.eq 5 16 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4046; let u1 := hm4047; let u2 := hm4093; hr4127 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4211 : R.eq 1 19 = false → R.eq 3 17 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4078; let u2 := hm4130; hr4132 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4221 : R.eq 4 14 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4003; let u2 := hm4013; let u3 := hm4021; let u4 := hm4069; let u5 := hm4082; let u6 := hm4085; let u7 := hm4097; let u8 := hm4102; let u9 := hm4112; let u10 := hm4115; let u11 := hm4126; let u12 := hm4130; let u13 := R.transF1 (R.symm 4 14 a0) u8; let u14 := R.transF1 (R.symm 4 14 a0) u0; let u15 := R.transF1 (R.symm 4 14 a0) u2; let u16 := R.transF1 (R.symm 4 14 a0) (R.symmF u4); let u17 := of_f (fun u_h => c4153 u13 u_h u14); let u18 := of_f (fun u_h => c4207 u15 u_h u16); let u19 := R.transF1 (R.symm 3 7 u17) u12; let u20 := R.trans 3 7 5 u17 (R.symm 5 7 u18); let u21 := R.transF2 (R.symm 3 5 u20) u3; let u22 := of_f (fun u_h => c4199 u19 u_h u15); let u23 := R.transF2 (R.symm 1 14 u22) u7; let u24 := of_f (fun u_h => c4211 u23 u21 u_h); let u25 := R.transF2 (R.symm 3 5 u20) u11; let u26 := R.transF2 (R.symm 1 14 u22) u1; let u27 := of_f (fun u_h => c4166 u23 u26 u_h); R.transC u24 (R.symm 12 19 u27) u25
  have c4222 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4003; let u2 := hm4013; let u3 := hm4020; let u4 := hm4021; let u5 := hm4057; let u6 := hm4067; let u7 := hm4069; let u8 := hm4085; let u9 := hm4093; let u10 := hm4097; let u11 := hm4099; let u12 := hm4102; let u13 := hm4113; let u14 := hm4129; let u15 := hm4142; let u16 := of_t (fun u_h => c4221 u_h); let u17 := R.transF1 a0 u1; let u18 := of_f (fun u_h => c4186 u16 u_h u17); let u19 := R.transF1 (R.symm 4 19 u18) u12; let u20 := R.transF2 (R.symm 4 19 u18) u8; let u21 := R.transF1 (R.symm 4 19 u18) u0; let u22 := R.transF1 (R.symm 4 19 u18) u2; let u23 := R.transF1 (R.symm 4 19 u18) (R.symmF u7); let u24 := of_f (fun u_h => c4181 u19 u_h u21); let u25 := of_f (fun u_h => c4208 u22 u_h u23); let u26 := of_f (fun u_h => c4174 u_h u22 u23); let u27 := R.trans 3 16 5 u24 (R.symm 5 16 u25); let u28 := R.transF2 (R.symm 2 9 u26) u6; let u29 := R.transF2 (R.symm 2 9 u26) (R.symmF u3); let u30 := R.transF2 (R.symm 3 5 u27) u4; let u31 := of_f (fun u_h => c4188 u28 u_h u20); let u32 := of_f (fun u_h => c4211 u_h u30 u21); let u33 := R.transF1 (R.symm 2 20 u31) (R.symmF u29); let u34 := R.transF2 (R.symm 1 19 u32) u8; let u35 := R.transF2 (R.symm 1 19 u32) (R.symmF u10); c4164 u35 u34 u33
  have c4223 : R.eq 4 19 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4013; let u2 := hm4020; let u3 := hm4021; let u4 := hm4057; let u5 := hm4067; let u6 := hm4069; let u7 := hm4085; let u8 := hm4093; let u9 := hm4097; let u10 := hm4099; let u11 := hm4102; let u12 := hm4129; let u13 := hm4142; let u14 := R.transF1 (R.symm 4 19 a0) u11; let u15 := R.transF2 (R.symm 4 19 a0) u7; let u16 := R.transF1 (R.symm 4 19 a0) u0; let u17 := R.transF1 (R.symm 4 19 a0) u1; let u18 := R.transF1 (R.symm 4 19 a0) (R.symmF u6); let u19 := of_f (fun u_h => c4181 u14 u_h u16); let u20 := of_f (fun u_h => c4208 u17 u_h u18); let u21 := of_f (fun u_h => c4174 u_h u17 u18); let u22 := R.trans 3 16 5 u19 (R.symm 5 16 u20); let u23 := R.transF2 (R.symm 3 5 u22) u3; let u24 := of_f (fun u_h => c4211 u_h u23 u16); let u25 := R.transF2 (R.symm 1 19 u24) u7; let u26 := R.transF2 (R.symm 2 9 u21) u5; let u27 := R.transF2 (R.symm 2 9 u21) (R.symmF u2); let u28 := R.transF2 (R.symm 1 19 u24) (R.symmF u9); let u29 := of_f (fun u_h => c4164 u28 u25 u_h); let u30 := of_f (fun u_h => c4188 u26 u_h u15); R.transC u30 (R.symm 8 20 u29) u27
  have c4229 : R.eq 4 20 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4013; let u2 := hm4021; let u3 := hm4057; let u4 := hm4069; let u5 := hm4085; let u6 := hm4093; let u7 := hm4097; let u8 := hm4098; let u9 := hm4102; let u10 := hm4113; let u11 := hm4117; let u12 := hm4121; let u13 := hm4130; let u14 := of_t (fun u_h => c4221 u_h); let u15 := of_t (fun u_h => c4222 u_h); let u16 := of_t (fun u_h => c4223 u_h); let u17 := of_f (fun u_h => c4186 u14 u16 u_h); let u18 := R.transF1 (R.symm 14 18 u17) u3; let u19 := R.transF1 (R.symm 4 20 a0) u9; let u20 := R.transF1 (R.symm 4 20 a0) u0; let u21 := R.transF1 (R.symm 4 20 a0) u1; let u22 := R.transF1 (R.symm 4 20 a0) (R.symmF u4); let u23 := of_f (fun u_h => c4195 u19 u_h u20); let u24 := of_f (fun u_h => c4173 u21 u_h u22); let u25 := R.transF1 (R.symm 3 11 u23) u13; let u26 := R.trans 3 11 5 u23 (R.symm 5 11 u24); let u27 := of_f (fun u_h => c4182 u25 u_h u21); let u28 := R.transF2 (R.symm 3 5 u26) u2; let u29 := R.transF2 (R.symm 1 20 u27) (R.symmF u5); let u30 := R.transF2 (R.symm 1 20 u27) (R.symmF u15); let u31 := of_f (fun u_h => c4194 u_h u30 u18); let u32 := R.trans 9 1 20 (R.symm 1 9 u31) u27; let u33 := R.transF1 (R.symm 9 20 u32) u12; let u34 := of_f (fun u_h => c4200 u_h u20 u33); let u35 := R.transF2 (R.symm 3 14 u34) u7; c4211 u29 u28 u35
  have c4236 : R.eq 9 20 = true → False := fun a0 => let u0 := hm4004; let u1 := hm4058; let u2 := hm4097; let u3 := hm4121; let u4 := of_t (fun u_h => c4223 u_h); let u5 := of_t (fun u_h => c4229 u_h); let u6 := R.transF1 (R.symm 9 20 a0) u1; let u7 := R.transF1 (R.symm 9 20 a0) u3; let u8 := R.transF2 (R.symm 9 20 a0) (R.symmF u0); let u9 := of_f (fun u_h => c4184 u6 u_h u5); let u10 := of_f (fun u_h => c4200 u_h u6 u7); let u11 := R.transF2 u9 u4; let u12 := R.transF2 (R.symm 3 14 u10) u2; c4205 u12 u8 u11
  have c4237 : R.eq 1 18 = true → False := fun a0 => let u0 := hm4013; let u1 := hm4031; let u2 := hm4097; let u3 := hm4098; let u4 := hm4099; let u5 := hm4113; let u6 := hm4115; let u7 := hm4117; let u8 := of_t (fun u_h => c4221 u_h); let u9 := of_t (fun u_h => c4223 u_h); let u10 := of_f (fun u_h => c4186 u8 u9 u_h); let u11 := R.transF1 (R.symm 14 18 u10) u6; let u12 := R.transF1 (R.symm 1 18 a0) (R.symmF u3); let u13 := R.symm 19 2 (r4_2 hr4005 (R.symmF u5) (R.symmF u9) (R.symmF u1) (R.symmF u12) (R.symmF u0)); let u14 := of_f (fun u_h => c4185 u_h u12 u11); R.transC (R.symm 2 9 u14) u13 u4
  exact let u0 := hm4035; let u1 := hm4057; let u2 := hm4072; let u3 := hm4097; let u4 := hm4112; let u5 := hm4113; let u6 := hm4117; let u7 := hm4126; let u8 := of_t (fun u_h => c4221 u_h); let u9 := of_t (fun u_h => c4223 u_h); let u10 := of_f (fun u_h => c4186 u8 u9 u_h); let u11 := R.transF1 (R.symm 14 18 u10) u1; let u12 := of_t (fun u_h => c4236 u_h); let u13 := of_t (fun u_h => c4237 u_h); let u14 := of_f (fun u_h => c4194 u_h u13 u11); let u15 := R.transF1 u10 u13; let u16 := R.transF2 (R.symm 1 9 u14) u12; let u17 := R.transF2 u14 u4; let u18 := of_f (fun u_h => c4164 u15 u16 u_h); let u19 := of_f (fun u_h => c4163 u_h u17 u12); R.transC u19 (R.symm 8 20 u18) u0

theorem bad24_71 : ¬ PathGood 2 4 (codeToTourney 7 524900) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524900 c
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4027 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4062 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm3993 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4052 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4112 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4079 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4118 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4077 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4122 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4151 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4066 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4086 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4136 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4032 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4116 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4132 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4007 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4106 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4147 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4023 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4127 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4099 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4134 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4047 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4049 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4036 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4091 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4001 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4046 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4105 : R.eq 6 19 = false := hm2_of hnomono 0 4 6 rfl
  have hm4124 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4017 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4029 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4074 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4117 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4150 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4107 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hr4061 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4082 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 5 = false → R.eq 11 2 = false → R.eq 11 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 6 5 1 2 3 rfl
  have hr4084 : R.eq 2 5 = false → R.eq 2 9 = false → R.eq 2 19 = false → R.eq 5 9 = false → R.eq 5 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 1 2 3 4 6 rfl
  have hr4093 : R.eq 5 4 = false → R.eq 5 0 = false → R.eq 5 6 = false → R.eq 4 0 = false → R.eq 4 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 2 3 1 0 4 rfl
  have hr4113 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 3 4 1 2 rfl
  have hr4114 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4119 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4121 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 6 = false → R.eq 13 3 = false → R.eq 13 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 6 5 3 0 4 rfl
  have hr4128 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4142 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 5 = false → R.eq 7 2 = false → R.eq 7 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 5 4 1 2 3 rfl
  have hr4145 : R.eq 19 16 = false → R.eq 19 2 = false → R.eq 19 5 = false → R.eq 16 2 = false → R.eq 16 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 4 6 1 2 3 rfl
  have hr4154 : R.eq 0 6 = false → R.eq 0 8 = false → R.eq 0 5 = false → R.eq 6 8 = false → R.eq 6 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 1 0 4 2 3 rfl
  have hr3992 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr4035 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4000 : R.eq 19 18 = false → R.eq 19 4 = false → R.eq 19 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 4 6 3 1 2 rfl
  have c4187 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4027; let u2 := hm4062; hr4061 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4200 : R.eq 2 20 = false → R.eq 5 11 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4052; let u2 := hm4112; hr4082 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4202 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4079; let u1 := hm4112; let u2 := hm4118; hr4084 u1 a0 a1 u0 a2 u2
  have c4207 : R.eq 0 5 = false → R.eq 4 6 = false → R.eq 5 6 = false → False := fun a0 a1 a2 => let u0 := hm4077; let u1 := hm4122; let u2 := hm4151; hr4093 (R.symmF u0) (R.symmF a0) a2 (R.symmF u1) a1 u2
  have c4221 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4066; let u1 := hm4086; let u2 := hm4136; hr4113 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4222 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4116; let u2 := hm4132; hr4114 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4224 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4106; let u2 := hm4147; hr4119 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4226 : R.eq 3 20 = false → R.eq 6 13 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4127; let u2 := hm4147; hr4121 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4230 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4099; let u1 := hm4106; let u2 := hm4147; hr4128 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4240 : R.eq 2 14 = false → R.eq 5 7 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4066; let u1 := hm4112; let u2 := hm4134; hr4142 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4242 : R.eq 2 19 = false → R.eq 5 16 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4049; let u2 := hm4112; hr4145 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4248 : R.eq 0 5 = false → R.eq 0 8 = false → R.eq 5 6 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4091; let u2 := hm4151; hr4154 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c4259 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4001; let u2 := hm4007; let u3 := hm4036; let u4 := hm4046; let u5 := hm4062; let u6 := hm4077; let u7 := hm4105; let u8 := hm4106; let u9 := hm4116; let u10 := hm4124; let u11 := hm4127; let u12 := hm4132; let u13 := hm4147; let u14 := hm4151; let u15 := R.transF1 a0 u7; let u16 := R.transF1 (R.symm 13 19 a0) u8; let u17 := R.transF1 (R.symm 18 20 a1) u4; let u18 := of_f (fun u_h => c4226 u17 u15 u_h); let u19 := R.transF1 (R.symm 6 20 u18) u14; let u20 := R.transF1 a1 u0; let u21 := of_f (fun u_h => c4222 u_h u16 u20); let u22 := R.transF1 (R.symm 4 14 u21) u2; let u23 := R.transF1 (R.symm 4 14 u21) (R.symmF u6); let u24 := of_f (fun u_h => c4240 u22 u_h u23); let u25 := R.transF1 u24 u1; let u26 := R.transF2 (R.symm 5 7 u24) (R.symmF u10); let u27 := of_f (fun u_h => c4248 u25 u_h u26); let u28 := R.transF1 (R.symm 6 20 u18) u26; let u29 := R.transF2 u27 u19; hr3992 (R.symmF u0) (R.symmF u29) (R.symmF u28) (R.symmF u5) (R.symmF u23) (R.symmF u3)
  have c4260 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3997; let u1 := hm4007; let u2 := hm4017; let u3 := hm4029; let u4 := hm4032; let u5 := hm4036; let u6 := hm4062; let u7 := hm4074; let u8 := hm4077; let u9 := hm4105; let u10 := hm4112; let u11 := hm4117; let u12 := hm4118; let u13 := hm4122; let u14 := hm4147; let u15 := hm4150; let u16 := hm4151; let u17 := of_t (fun u_h => c4259 u_h a0); let u18 := R.transF1 (R.symm 18 20 a0) u4; let u19 := of_f (fun u_h => c4230 u_h u18 u17); let u20 := R.transF2 (R.symm 4 19 u19) (R.symmF u9); let u21 := R.transF1 (R.symm 4 19 u19) u1; let u22 := R.transF1 (R.symm 4 19 u19) (R.symmF u8); let u23 := of_f (fun u_h => c4202 u_h u21 u22); let u24 := of_f (fun u_h => c4242 u21 u_h u22); let u25 := R.transF2 (R.symm 2 9 u23) u7; let u26 := R.transF2 (R.symm 2 9 u23) (R.symmF u2); let u27 := R.transF1 u24 u15; let u28 := of_f (fun u_h => c4224 u25 u_h u18); let u29 := of_f (fun u_h => c4207 u27 u20 u_h); let u30 := R.transF1 (R.symm 2 20 u28) u11; let u31 := R.transF1 (R.symm 2 20 u28) (R.symmF u10); let u32 := R.transF1 (R.symm 2 20 u28) (R.symmF u26); let u33 := of_f (fun u_h => c4187 u_h u30 u32); let u34 := R.symm 14 5 (r4_4 hr3992 (R.symmF u0) (R.symmF u32) (R.symmF u31) (R.symmF u6) (R.symmF u5)); let u35 := R.transF1 (R.symm 1 14 u33) (R.symmF u3); R.transC (R.symm 5 6 u29) u34 u35
  have c4261 : R.eq 4 19 = true → R.eq 13 19 = false → False := fun a0 _ => let u0 := hm3997; let u1 := hm4007; let u2 := hm4017; let u3 := hm4029; let u4 := hm4036; let u5 := hm4062; let u6 := hm4074; let u7 := hm4077; let u8 := hm4099; let u9 := hm4105; let u10 := hm4112; let u11 := hm4117; let u12 := hm4118; let u13 := hm4122; let u14 := hm4147; let u15 := hm4150; let u16 := hm4151; let u17 := R.transF2 (R.symm 4 19 a0) u8; let u18 := R.transF2 (R.symm 4 19 a0) (R.symmF u9); let u19 := R.transF1 (R.symm 4 19 a0) u1; let u20 := R.transF1 (R.symm 4 19 a0) (R.symmF u7); let u21 := of_f (fun u_h => c4202 u_h u19 u20); let u22 := of_f (fun u_h => c4242 u19 u_h u20); let u23 := R.transF2 (R.symm 2 9 u21) u6; let u24 := of_f (fun u_h => c4224 u23 u_h u17); let u25 := R.transF2 (R.symm 2 9 u21) (R.symmF u2); let u26 := R.transF1 u22 u15; let u27 := R.transF1 (R.symm 2 20 u24) u11; let u28 := R.transF1 (R.symm 2 20 u24) (R.symmF u10); let u29 := R.transF1 (R.symm 2 20 u24) (R.symmF u25); let u30 := R.symm 14 5 (r4_4 hr3992 (R.symmF u0) (R.symmF u29) (R.symmF u28) (R.symmF u5) (R.symmF u4)); let u31 := of_f (fun u_h => c4207 u26 u18 u_h); let u32 := of_f (fun u_h => c4187 u_h u27 u29); let u33 := R.trans 6 5 14 (R.symm 5 6 u31) u30; R.transC u32 (R.symm 6 14 u33) u3
  have c4262 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4001; let u2 := hm4007; let u3 := hm4036; let u4 := hm4062; let u5 := hm4077; let u6 := hm4116; let u7 := hm4122; let u8 := hm4124; let u9 := hm4132; let u10 := hm4147; let u11 := of_t (fun u_h => c4261 u_h a0); let u12 := of_f (fun u_h => c4222 u_h u11 a1); let u13 := of_f (fun u_h => c4230 u11 u_h a0); let u14 := R.transF1 (R.symm 4 14 u12) u2; let u15 := R.transF1 (R.symm 4 14 u12) (R.symmF u5); let u16 := R.transF1 (R.symm 4 20 u13) u7; let u17 := R.transF1 (R.symm 4 20 u13) (R.symmF u5); let u18 := of_f (fun u_h => c4240 u14 u_h u15); let u19 := R.symm 20 8 (r4_1 hr3992 (R.symmF u0) (R.symmF u17) (R.symmF u4) (R.symmF u15) (R.symmF u3)); let u20 := R.transF1 u18 u1; let u21 := R.transF2 (R.symm 5 7 u18) (R.symmF u8); let u22 := R.transF1 u19 u16; c4248 u20 u22 u21
  have c4263 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3997; let u1 := hm4001; let u2 := hm4007; let u3 := hm4036; let u4 := hm4046; let u5 := hm4062; let u6 := hm4077; let u7 := hm4105; let u8 := hm4106; let u9 := hm4116; let u10 := hm4124; let u11 := hm4127; let u12 := hm4132; let u13 := hm4147; let u14 := hm4151; let u15 := of_f (fun u_h => c4262 u_h a0); let u16 := R.transF1 (R.symm 13 19 u15) u8; let u17 := R.transF1 (R.symm 13 19 u15) u11; let u18 := R.transF1 u15 u7; let u19 := of_f (fun u_h => c4222 u_h u16 a0); let u20 := R.symm 14 3 (r4_2 hr4035 u9 a0 (R.symmF u12) (R.symmF u17) (R.symmF u4)); let u21 := R.transF1 (R.symm 4 14 u19) u2; let u22 := R.transF1 (R.symm 4 14 u19) (R.symmF u6); let u23 := R.transF2 (R.symm 3 14 u20) u0; let u24 := of_f (fun u_h => c4240 u21 u_h u22); let u25 := of_f (fun u_h => c4226 u23 u18 u_h); let u26 := R.transF1 u24 u1; let u27 := R.transF2 (R.symm 5 7 u24) (R.symmF u10); let u28 := of_f (fun u_h => c4248 u26 u_h u27); let u29 := R.transF1 (R.symm 6 20 u25) u14; let u30 := R.transF2 u28 u29; let u31 := R.symm 20 5 (r4_2 hr3992 (R.symmF u0) (R.symmF u30) (R.symmF u5) (R.symmF u22) (R.symmF u3)); R.transC u31 (R.symm 6 20 u25) u27
  have c4270 : R.eq 2 18 = true → R.eq 4 20 = false → R.eq 13 18 = false → False := fun a0 a1 a2 => let u0 := hm4147; let u1 := of_t (fun u_h => c4260 u_h); let u2 := R.transF2 (R.symm 2 18 a0) u1; let u3 := R.transF2 (R.symm 2 18 a0) (R.symmF a2); c4224 u3 u2 a1
  have c4271 : R.eq 2 18 = false → R.eq 4 19 = false → False := fun a0 a1 => let u0 := hm4007; let u1 := hm4032; let u2 := hm4118; let u3 := hm4132; let u4 := hm4134; let u5 := hm4136; let u6 := of_f (fun u_h => c4263 u_h); let u7 := R.transF1 (R.symm 14 18 u6) u4; let u8 := R.symm 19 2 (r4_2 hr4000 (R.symmF u3) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)); let u9 := of_f (fun u_h => c4221 u_h a0 u7); R.transC (R.symm 2 9 u9) u8 u2
  have c4272 : R.eq 13 19 = true → False := fun a0 => let u0 := hm3997; let u1 := hm4007; let u2 := hm4036; let u3 := hm4062; let u4 := hm4077; let u5 := hm4105; let u6 := hm4106; let u7 := hm4107; let u8 := hm4112; let u9 := hm4118; let u10 := hm4122; let u11 := hm4132; let u12 := hm4136; let u13 := of_f (fun u_h => c4263 u_h); let u14 := R.transF2 (R.symm 13 19 a0) (R.symmF u11); let u15 := R.transF1 (R.symm 13 19 a0) u6; let u16 := of_f (fun u_h => c4271 u_h u15); let u17 := R.transF2 (R.symm 2 18 u16) u11; let u18 := R.trans 2 18 14 u16 (R.symm 14 18 u13); let u19 := R.transF2 (R.symm 2 18 u16) (R.symmF u12); let u20 := R.transF1 (R.symm 2 14 u18) (R.symmF u8); let u21 := of_f (fun u_h => c4202 u19 u17 u_h); let u22 := R.transF2 (R.symm 5 19 u21) (R.symmF u5); let u23 := of_f (fun u_h => c4270 u16 u_h u14); let u24 := R.transF1 (R.symm 4 20 u23) u10; let u25 := R.transF1 (R.symm 4 20 u23) u1; let u26 := R.transF1 (R.symm 4 20 u23) (R.symmF u4); let u27 := of_f (fun u_h => c4200 u25 u_h u26); let u28 := R.symm 20 8 (r4_1 hr3992 (R.symmF u0) (R.symmF u26) (R.symmF u3) (R.symmF u20) (R.symmF u2)); let u29 := R.transF1 u27 u7; let u30 := R.transF1 u28 u24; c4248 u29 u30 u22
  exact let u0 := hm3997; let u1 := hm4007; let u2 := hm4036; let u3 := hm4062; let u4 := hm4077; let u5 := hm4105; let u6 := hm4107; let u7 := hm4112; let u8 := hm4118; let u9 := hm4122; let u10 := hm4132; let u11 := hm4136; let u12 := hm4147; let u13 := of_f (fun u_h => c4263 u_h); let u14 := of_t (fun u_h => c4272 u_h); let u15 := of_t (fun u_h => c4261 u_h u14); let u16 := of_f (fun u_h => c4230 u15 u_h u14); let u17 := of_f (fun u_h => c4271 u_h u15); let u18 := R.transF1 (R.symm 4 20 u16) u9; let u19 := R.transF1 (R.symm 4 20 u16) u1; let u20 := R.transF1 (R.symm 4 20 u16) (R.symmF u4); let u21 := R.transF2 (R.symm 2 18 u17) u10; let u22 := R.trans 2 18 14 u17 (R.symm 14 18 u13); let u23 := R.transF2 (R.symm 2 18 u17) (R.symmF u11); let u24 := of_f (fun u_h => c4200 u19 u_h u20); let u25 := R.transF1 (R.symm 2 14 u22) (R.symmF u7); let u26 := of_f (fun u_h => c4202 u23 u21 u_h); let u27 := R.transF1 u24 u6; let u28 := R.symm 20 8 (r4_1 hr3992 (R.symmF u0) (R.symmF u20) (R.symmF u3) (R.symmF u25) (R.symmF u2)); let u29 := R.transF2 (R.symm 5 19 u26) (R.symmF u5); let u30 := of_f (fun u_h => c4248 u27 u_h u29); R.transC u30 u28 u18

theorem bad24_72 : ¬ PathGood 2 4 (codeToTourney 7 525860) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 525860 c
  have hm4021 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm4086 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4156 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm3999 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4073 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4149 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4022 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4097 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4125 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4004 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4095 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4151 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4015 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm4055 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4089 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm4119 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4128 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4035 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4147 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4010 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4115 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4166 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4110 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4020 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4030 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4056 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4057 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4127 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4013 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4031 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm4084 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm4106 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4133 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4138 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4150 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm4081 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4083 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4003 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4068 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4185 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hr4028 : R.eq 5 9 = false → R.eq 5 6 = false → R.eq 5 10 = false → R.eq 9 6 = false → R.eq 9 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 2 3 4 0 5 rfl
  have hr4029 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 5 4 1 2 rfl
  have hr4037 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 5 = false → R.eq 19 17 = false → R.eq 19 5 = false → R.eq 17 5 = false → False := hr4_of hnorain 5 4 6 2 3 rfl
  have hr4046 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 3 4 1 0 rfl
  have hr4078 : R.eq 18 3 = false → R.eq 18 10 = false → R.eq 18 14 = false → R.eq 3 10 = false → R.eq 3 14 = false → R.eq 10 14 = false → False := hr4_of hnorain 6 3 0 5 4 rfl
  have hr4092 : R.eq 2 5 = false → R.eq 2 9 = false → R.eq 2 19 = false → R.eq 5 9 = false → R.eq 5 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 1 2 3 4 6 rfl
  have hr4121 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 3 4 1 2 rfl
  have hr4122 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 10 = false → R.eq 9 6 = false → R.eq 9 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 6 3 4 0 5 rfl
  have hr4123 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4130 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4132 : R.eq 3 10 = false → R.eq 3 14 = false → R.eq 3 7 = false → R.eq 10 14 = false → R.eq 10 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 0 5 4 1 rfl
  have hr4140 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4141 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 3 4 2 0 rfl
  have hr4143 : R.eq 19 16 = false → R.eq 19 2 = false → R.eq 19 1 = false → R.eq 16 2 = false → R.eq 16 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 4 6 1 2 0 rfl
  have hr4148 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 5 4 1 2 0 rfl
  have hr4158 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 5 = false → R.eq 7 2 = false → R.eq 7 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 5 4 1 2 3 rfl
  have hr4162 : R.eq 19 16 = false → R.eq 19 2 = false → R.eq 19 5 = false → R.eq 16 2 = false → R.eq 16 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 4 6 1 2 3 rfl
  have hr4183 : R.eq 19 18 = false → R.eq 19 3 = false → R.eq 19 10 = false → R.eq 18 3 = false → R.eq 18 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 4 6 3 0 5 rfl
  have hr4184 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 5 4 1 0 rfl
  have hr4038 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr3995 : R.eq 5 9 = false → R.eq 5 19 = false → R.eq 5 20 = false → R.eq 9 19 = false → R.eq 9 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 2 3 4 6 5 rfl
  have hr4049 : R.eq 14 19 = false → R.eq 14 16 = false → R.eq 14 2 = false → R.eq 19 16 = false → R.eq 19 2 = false → R.eq 16 2 = false → False := hr4_of hnorain 5 4 6 1 2 rfl
  have hr4000 : R.eq 19 18 = false → R.eq 19 4 = false → R.eq 19 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 4 6 3 1 2 rfl
  have c4192 : R.eq 5 6 = false → R.eq 5 10 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4086; let u2 := hm4156; hr4028 u1 a0 a1 (R.symmF u2) a2 u0
  have c4193 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4073; let u2 := hm4149; hr4029 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4196 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4097; let u2 := hm4125; hr4037 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4202 : R.eq 0 9 = false → R.eq 0 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4095; let u2 := hm4151; hr4046 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4222 : R.eq 3 14 = false → R.eq 10 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4055; let u2 := hm4089; hr4078 (R.symmF u1) (R.symmF a1) (R.symmF a2) u2 a0 u0
  have c4229 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4086; let u1 := hm4119; let u2 := hm4128; hr4092 u1 a0 a1 u0 a2 u2
  have c4250 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4073; let u1 := hm4095; let u2 := hm4151; hr4121 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4251 : R.eq 6 18 = false → R.eq 9 10 = false → R.eq 10 18 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4151; let u2 := hm4156; hr4122 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) a1 u0
  have c4252 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4125; let u2 := hm4147; hr4123 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4256 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4115; let u2 := hm4166; hr4130 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4258 : R.eq 3 7 = false → R.eq 3 14 = false → R.eq 7 10 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4089; let u2 := hm4149; hr4132 u1 a1 a0 u0 (R.symmF a2) (R.symmF u2)
  have c4264 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4110; let u1 := hm4115; let u2 := hm4166; hr4140 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4265 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4030; let u2 := hm4151; hr4141 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4267 : R.eq 1 16 = false → R.eq 1 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4056; let u1 := hm4057; let u2 := hm4127; hr4143 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4270 : R.eq 1 7 = false → R.eq 1 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm4073; let u1 := hm4127; let u2 := hm4149; hr4148 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4276 : R.eq 2 14 = false → R.eq 5 7 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4073; let u1 := hm4119; let u2 := hm4149; hr4158 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4279 : R.eq 2 19 = false → R.eq 5 16 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4056; let u1 := hm4057; let u2 := hm4119; hr4162 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4298 : R.eq 3 19 = false → R.eq 10 18 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4055; let u1 := hm4089; let u2 := hm4147; hr4183 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4299 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4004; let u2 := hm4149; hr4184 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4301 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm4010; let u1 := hm4013; let u2 := hm4015; let u3 := hm4031; let u4 := hm4055; let u5 := hm4084; let u6 := hm4097; let u7 := hm4106; let u8 := hm4110; let u9 := hm4115; let u10 := hm4125; let u11 := hm4133; let u12 := hm4138; let u13 := hm4147; let u14 := hm4149; let u15 := hm4150; let u16 := R.transF1 (R.symm 13 19 a0) u9; let u17 := R.transF1 (R.symm 13 19 a0) u12; let u18 := R.transF1 (R.symm 13 19 a0) u3; let u19 := of_f (fun u_h => c4298 u17 u_h u18); let u20 := R.transF1 (R.symm 10 18 u19) (R.symmF u2); let u21 := of_f (fun u_h => c4252 u_h u16 u20); let u22 := R.symm 14 3 (r4_2 hr4038 u10 u20 (R.symmF u13) (R.symmF u17) (R.symmF u4)); let u23 := R.transF1 (R.symm 3 14 u22) (R.symmF u7); let u24 := R.transF1 (R.symm 10 18 u19) u5; let u25 := R.transF1 (R.symm 10 18 u19) u15; let u26 := R.transF1 (R.symm 4 14 u21) u11; let u27 := R.transF1 (R.symm 4 14 u21) u0; let u28 := of_f (fun u_h => c4276 u27 u_h u23); let u29 := R.transF1 (R.symm 18 20 a1) u24; let u30 := R.transF1 (R.symm 18 20 a1) u25; let u31 := of_f (fun u_h => c4299 u26 u29 u_h); let u32 := R.trans 5 7 20 u28 u31; let u33 := R.transF2 (R.symm 5 20 u32) (R.symmF u8); let u34 := R.transF1 u31 u30; let u35 := of_f (fun u_h => c4196 u23 u33 u_h); let u36 := of_f (fun u_h => c4270 u34 u_h u27); R.transC u36 u35 u1
  have c4302 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4010; let u2 := hm4035; let u3 := hm4056; let u4 := hm4057; let u5 := hm4081; let u6 := hm4083; let u7 := hm4086; let u8 := hm4110; let u9 := hm4119; let u10 := hm4125; let u11 := hm4128; let u12 := hm4151; let u13 := hm4166; let u14 := of_t (fun u_h => c4301 u_h a0); let u15 := R.transF1 (R.symm 18 20 a0) u12; let u16 := R.transF1 (R.symm 18 20 a0) u2; let u17 := of_f (fun u_h => c4264 u_h u16 u14); let u18 := R.transF1 (R.symm 4 19 u17) (R.symmF u6); let u19 := r4_2 hr3995 u7 u18 u11 u15 u8; let u20 := R.transF2 (R.symm 5 20 u19) (R.symmF u0); let u21 := R.transF1 (R.symm 4 19 u17) u1; let u22 := of_f (fun u_h => c4229 u_h u21 u18); let u23 := of_f (fun u_h => c4279 u21 u_h u18); let u24 := R.transF2 (R.symm 2 9 u22) u5; let u25 := R.transF1 (R.symm 5 16 u23) (R.symmF u20); let u26 := of_f (fun u_h => c4256 u24 u_h u16); let u27 := R.symm 14 2 (r4_2 hr4049 u10 u25 (R.symmF u4) (R.symmF u21) (R.symmF u3)); R.transC (R.symm 2 14 u27) u26 u0
  have c4303 : R.eq 5 7 = true → R.eq 7 20 = true → R.eq 5 14 = false → False := fun a0 a1 _ => let u0 := hm4073; let u1 := hm4081; let u2 := hm4083; let u3 := hm4110; let u4 := hm4119; let u5 := hm4128; let u6 := hm4147; let u7 := hm4151; let u8 := hm4166; let u9 := of_t (fun u_h => c4302 u_h); let u10 := R.transF1 (R.symm 5 7 a0) u2; let u11 := R.trans 5 7 20 a0 a1; let u12 := R.transF2 (R.symm 7 20 a1) (R.symmF u9); let u13 := R.transF1 (R.symm 7 20 a1) u0; let u14 := R.transF1 (R.symm 7 20 a1) u10; let u15 := of_f (fun u_h => c4256 u_h u13 u14); let u16 := R.transF2 (R.symm 2 13 u15) (R.symmF u1); let u17 := R.transF2 (R.symm 5 20 u11) (R.symmF u3); let u18 := of_f (fun u_h => c4229 u16 u_h u17); let u19 := of_f (fun u_h => c4250 u16 u_h u12); R.transC (R.symm 2 18 u19) u18 u6
  have c4304 : R.eq 7 20 = true → R.eq 5 14 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4035; let u2 := hm4083; let u3 := hm4086; let u4 := hm4095; let u5 := hm4110; let u6 := hm4125; let u7 := hm4128; let u8 := hm4147; let u9 := of_t (fun u_h => c4303 u_h a0 a1); let u10 := R.transF1 (R.symm 7 20 a0) (R.symmF u4); let u11 := R.transF1 (R.symm 7 20 a0) u9; let u12 := r4_1 hr3995 u3 u11 u7 u10 u5; let u13 := R.transF1 (R.symm 5 19 u12) u2; let u14 := of_f (fun u_h => c4276 u_h u9 a1); let u15 := R.transF2 (R.symm 2 14 u14) u6; let u16 := R.transF2 (R.symm 2 14 u14) a2; hr4000 (R.symmF u8) (R.symmF u13) (R.symmF u15) (R.symmF u1) (R.symmF u16) (R.symmF u0)
  have c4305 : R.eq 2 14 = true → R.eq 5 14 = false → R.eq 14 18 = false → False := fun a0 _ a2 => let u0 := hm3999; let u1 := hm4010; let u2 := hm4035; let u3 := hm4081; let u4 := hm4083; let u5 := hm4110; let u6 := hm4119; let u7 := hm4125; let u8 := hm4128; let u9 := hm4147; let u10 := hm4166; let u11 := R.transF2 (R.symm 2 14 a0) u0; let u12 := R.transF2 (R.symm 2 14 a0) u7; let u13 := R.transF2 (R.symm 2 14 a0) a2; let u14 := R.symm 19 4 (r4_1 hr4000 (R.symmF u9) (R.symmF u12) (R.symmF u2) (R.symmF u13) (R.symmF u1)); let u15 := R.transF1 (R.symm 4 19 u14) (R.symmF u4); let u16 := R.transF2 (R.symm 4 19 u14) u5; let u17 := of_f (fun u_h => c4229 u_h u12 u15); let u18 := of_f (fun u_h => c4256 u_h u11 u16); R.transC (R.symm 2 9 u17) u18 u3
  have c4306 : R.eq 5 14 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 _ a2 => let u0 := hm4010; let u1 := hm4035; let u2 := hm4056; let u3 := hm4057; let u4 := hm4073; let u5 := hm4083; let u6 := hm4110; let u7 := hm4125; let u8 := hm4147; let u9 := hm4149; let u10 := of_t (fun u_h => c4302 u_h); let u11 := of_t (fun u_h => c4305 u_h a0 a2); let u12 := of_t (fun u_h => c4304 u_h a0 a2); let u13 := of_f (fun u_h => c4193 u11 u_h u12); let u14 := R.transF2 (R.symm 2 20 u13) (R.symmF u6); let u15 := R.transF2 (R.symm 2 20 u13) (R.symmF u10); let u16 := R.symm 19 4 (r4_1 hr4000 (R.symmF u8) (R.symmF u14) (R.symmF u1) (R.symmF u15) (R.symmF u0)); let u17 := r4_1 hr4049 u7 (R.symmF u11) (R.symmF u3) (R.symmF u14) (R.symmF u2); let u18 := R.transF1 (R.symm 4 19 u16) (R.symmF u5); let u19 := R.transF1 (R.symm 14 16 u17) a0; c4279 u14 u19 u18
  have c4307 : R.eq 5 14 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4003; let u2 := hm4015; let u3 := hm4086; let u4 := hm4089; let u5 := hm4106; let u6 := hm4110; let u7 := hm4125; let u8 := hm4128; let u9 := hm4156; let u10 := of_t (fun u_h => c4302 u_h); let u11 := R.transF2 (R.symm 5 14 a0) u0; let u12 := R.transF2 (R.symm 5 14 a0) u7; let u13 := R.transF1 (R.symm 5 14 a0) u5; let u14 := R.transF2 (R.symm 5 14 a0) (R.symmF u1); let u15 := R.transF2 (R.symm 5 14 a0) (R.symmF u2); let u16 := r4_4 hr3995 u3 u12 u11 u8 u6; let u17 := of_f (fun u_h => c4222 u13 u_h a1); let u18 := of_f (fun u_h => c4192 u14 u15 u_h); let u19 := R.trans 10 9 20 (R.symm 9 10 u18) u16; R.transC (R.symm 10 18 u17) u19 u10
  have c4308 : R.eq 5 14 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4010; let u1 := hm4035; let u2 := hm4073; let u3 := hm4110; let u4 := hm4115; let u5 := hm4147; let u6 := hm4149; let u7 := of_t (fun u_h => c4302 u_h); let u8 := of_f (fun u_h => c4306 a0 u_h a1); let u9 := of_t (fun u_h => c4305 u_h a0 a1); let u10 := of_t (fun u_h => c4304 u_h a0 a1); let u11 := R.transF1 (R.symm 13 19 u8) u4; let u12 := of_f (fun u_h => c4193 u9 u_h u10); let u13 := R.transF2 (R.symm 2 20 u12) (R.symmF u3); let u14 := R.transF2 (R.symm 2 20 u12) (R.symmF u7); hr4000 (R.symmF u5) (R.symmF u11) (R.symmF u13) (R.symmF u1) (R.symmF u14) (R.symmF u0)
  have c4309 : R.eq 14 18 = false → False := fun a0 => let u0 := of_t (fun u_h => c4307 u_h a0); c4308 u0 a0
  exact let u0 := hm4003; let u1 := hm4015; let u2 := hm4055; let u3 := hm4068; let u4 := hm4073; let u5 := hm4084; let u6 := hm4095; let u7 := hm4128; let u8 := hm4147; let u9 := hm4149; let u10 := hm4150; let u11 := hm4151; let u12 := hm4156; let u13 := hm4185; let u14 := of_f (fun u_h => c4309 u_h); let u15 := R.transF1 u14 u2; let u16 := R.transF1 (R.symm 14 18 u14) u0; let u17 := R.transF1 (R.symm 14 18 u14) u1; let u18 := R.transF1 (R.symm 14 18 u14) u3; let u19 := R.transF1 (R.symm 14 18 u14) u9; let u20 := of_f (fun u_h => c4251 u16 u_h u17); let u21 := R.transF1 u20 u5; let u22 := R.transF1 u20 u10; let u23 := R.transF2 u20 u7; let u24 := R.transF1 (R.symm 9 10 u20) u6; let u25 := of_f (fun u_h => c4202 u21 u_h u19); let u26 := of_f (fun u_h => c4265 u22 u_h u18); let u27 := of_f (fun u_h => c4298 u_h u17 u23); let u28 := of_f (fun u_h => c4258 u_h u15 u24); let u29 := R.transF1 (R.symm 0 18 u25) (R.symmF u13); let u30 := R.transF2 (R.symm 1 18 u26) u8; let u31 := R.transF2 (R.symm 1 18 u26) (R.symmF u29); let u32 := R.transF1 u28 u4; let u33 := of_f (fun u_h => c4267 u31 u30 u_h); R.transC u33 (R.symm 3 19 u27) u32

theorem bad24_73 : ¬ PathGood 2 4 (codeToTourney 7 524961) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524961 c
  have hm3995 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm3998 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4140 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4006 : R.eq 7 19 = false := hm2_of hnomono 1 4 6 rfl
  have hm4094 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4137 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm3997 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm4009 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4011 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4013 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4025 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4027 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4028 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4060 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4063 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm4068 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4078 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4083 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4100 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4106 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4108 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4055 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4089 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4021 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4123 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4125 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4005 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm3999 : R.eq 0 7 = false := hm2_of hnomono 0 1 4 rfl
  have hm4086 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4114 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4122 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4074 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hr4023 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 5 4 0 1 rfl
  have hr4026 : R.eq 7 19 = false → R.eq 7 20 = false → R.eq 7 13 = false → R.eq 19 20 = false → R.eq 19 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 1 4 6 5 3 rfl
  have hr4050 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 7 = false → R.eq 13 4 = false → R.eq 13 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 6 5 3 1 4 rfl
  have hr4077 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 5 3 4 2 1 rfl
  have hr4054 : R.eq 2 7 = false → R.eq 2 19 = false → R.eq 2 20 = false → R.eq 7 19 = false → R.eq 7 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 2 1 4 6 5 rfl
  have hr4081 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 2 = false → R.eq 19 17 = false → R.eq 19 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 5 4 6 2 1 rfl
  have hr3992 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr4067 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr4084 : R.eq 19 20 = false → R.eq 19 12 = false → R.eq 19 2 = false → R.eq 20 12 = false → R.eq 20 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 4 6 5 2 1 rfl
  have hr4104 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4134 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 3 4 2 1 rfl
  have hr4138 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 1 = false → R.eq 19 17 = false → R.eq 19 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 5 4 6 2 0 rfl
  have c4156 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm3998; let u2 := hm4140; hr4023 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4157 : R.eq 7 13 = false → R.eq 7 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4094; let u2 := hm4137; hr4026 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c4164 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun _ a1 a2 => let u0 := hm3995; let u1 := hm3997; let u2 := hm4006; let u3 := hm4009; let u4 := hm4011; let u5 := hm4013; let u6 := hm4025; let u7 := hm4027; let u8 := hm4028; let u9 := hm4060; let u10 := hm4063; let u11 := hm4068; let u12 := hm4078; let u13 := hm4083; let u14 := hm4094; let u15 := hm4100; let u16 := hm4106; let u17 := hm4108; let u18 := hm4137; let u19 := R.symm 13 7 (r4_4 hr4050 (R.symmF u18) (R.symmF a1) (R.symmF a2) (R.symmF u15) u6); let u20 := R.transF1 (R.symm 7 13 u19) u10; let u21 := R.transF1 (R.symm 7 13 u19) (R.symmF u1); let u22 := R.symm 9 2 (r4_4 hr4077 (R.symmF u11) (R.symmF u21) (R.symmF u20) (R.symmF u3) (R.symmF u7)); let u23 := R.transF2 (R.symm 2 9 u22) u17; let u24 := R.transF2 (R.symm 2 9 u22) (R.symmF u12); let u25 := r4_2 hr4054 u10 u23 u2 a2 u14; let u26 := R.transF2 (R.symm 2 20 u25) (R.symmF u0); let u27 := R.transF1 (R.symm 2 20 u25) (R.symmF u7); let u28 := R.transF1 (R.symm 2 20 u25) (R.symmF u24); let u29 := r4_1 hr4081 u16 (R.symmF u26) (R.symmF u13) (R.symmF u23) (R.symmF u4); let u30 := R.symm 14 5 (r4_4 hr3992 (R.symmF u0) (R.symmF u27) (R.symmF u28) (R.symmF u9) (R.symmF u8)); R.transC u30 u29 u5
  have c4176 : R.eq 2 19 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4063; let u2 := hm4094; hr4054 u1 a0 a1 u0 a2 u2
  have c4185 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4027; let u2 := hm4060; hr4067 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4192 : R.eq 2 9 = false → R.eq 2 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4027; let u2 := hm4068; hr4077 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4195 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4083; let u2 := hm4106; hr4081 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4197 : R.eq 2 19 = false → R.eq 2 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4055; let u1 := hm4089; let u2 := hm4094; hr4084 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4211 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4106; let u2 := hm4123; hr4104 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4230 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4027; let u2 := hm4125; hr4134 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4233 : R.eq 1 14 = false → R.eq 1 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4083; let u2 := hm4106; hr4138 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4243 : R.eq 7 20 = true → R.eq 14 18 = false → False := fun a0 _ => let u0 := hm3997; let u1 := hm3999; let u2 := hm4011; let u3 := hm4063; let u4 := hm4086; let u5 := hm4089; let u6 := hm4094; let u7 := hm4106; let u8 := hm4114; let u9 := hm4122; let u10 := hm4140; let u11 := R.transF1 (R.symm 7 20 a0) u1; let u12 := R.transF1 (R.symm 7 20 a0) u8; let u13 := R.transF1 (R.symm 7 20 a0) u3; let u14 := R.transF1 (R.symm 7 20 a0) (R.symmF u0); let u15 := of_f (fun u_h => c4156 u_h u11 u12); let u16 := of_f (fun u_h => c4185 u_h u13 u14); let u17 := R.transF1 (R.symm 0 14 u15) (R.symmF u4); let u18 := R.transF2 u16 u2; let u19 := of_f (fun u_h => c4233 u17 u_h u18); let u20 := R.transF1 (R.symm 1 19 u19) (R.symmF u9); let u21 := of_f (fun u_h => c4197 u_h u13 u20); R.transC (R.symm 2 14 u16) u21 u7
  have c4244 : R.eq 7 20 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm3995; let u1 := hm3997; let u2 := hm4013; let u3 := hm4027; let u4 := hm4028; let u5 := hm4060; let u6 := hm4063; let u7 := hm4078; let u8 := hm4083; let u9 := hm4094; let u10 := hm4106; let u11 := hm4108; let u12 := hm4137; let u13 := of_f (fun u_h => c4157 u_h a0 a1); let u14 := R.transF1 (R.symm 7 13 u13) u6; let u15 := R.transF1 (R.symm 7 13 u13) (R.symmF u1); let u16 := of_f (fun u_h => c4192 u_h u14 u15); let u17 := R.transF2 (R.symm 2 9 u16) u11; let u18 := of_f (fun u_h => c4176 u17 u_h a0); let u19 := R.transF2 (R.symm 2 20 u18) (R.symmF u0); let u20 := R.transF1 (R.symm 2 20 u18) (R.symmF u3); let u21 := of_f (fun u_h => c4195 u19 u17 u_h); let u22 := R.transF1 u21 u2; let u23 := R.symm 20 5 (r4_2 hr3992 (R.symmF u0) (R.symmF u20) (R.symmF u5) (R.symmF u22) (R.symmF u4)); let u24 := R.transF2 (R.symm 2 9 u16) (R.symmF u7); R.transC u18 (R.symm 5 20 u23) u24
  have c4245 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3995; let u1 := hm4094; let u2 := hm4100; let u3 := hm4106; let u4 := hm4123; let u5 := of_t (fun u_h => c4243 u_h a0); let u6 := of_f (fun u_h => c4244 u5 u_h); let u7 := R.transF1 (R.symm 13 19 u6) u2; let u8 := of_f (fun u_h => c4164 u7 u_h u5); let u9 := of_f (fun u_h => c4211 u_h u7 a0); R.transC (R.symm 4 14 u9) u8 u0
  have c4251 : R.eq 2 19 = true → False := fun a0 => let u0 := hm4060; let u1 := hm4108; let u2 := hm4123; let u3 := of_f (fun u_h => c4245 u_h); let u4 := R.transF1 (R.symm 14 18 u3) u0; let u5 := R.transF2 (R.symm 2 19 a0) (R.symmF u2); let u6 := R.transF2 (R.symm 2 19 a0) (R.symmF u1); c4230 u6 u5 u4
  have c4252 : R.eq 4 19 = false → R.eq 7 20 = false → False := fun a0 a1 => let u0 := hm3995; let u1 := hm4013; let u2 := hm4027; let u3 := hm4028; let u4 := hm4060; let u5 := hm4063; let u6 := hm4074; let u7 := hm4083; let u8 := hm4094; let u9 := hm4106; let u10 := of_t (fun u_h => c4251 u_h); let u11 := of_f (fun u_h => c4164 a0 u_h a1); let u12 := of_f (fun u_h => c4176 u10 u_h a1); let u13 := R.transF1 (R.symm 4 20 u11) (R.symmF u6); let u14 := R.transF2 (R.symm 2 20 u12) (R.symmF u0); let u15 := R.transF1 (R.symm 2 20 u12) (R.symmF u2); let u16 := R.symm 14 5 (r4_4 hr3992 (R.symmF u0) (R.symmF u15) (R.symmF u13) (R.symmF u4) (R.symmF u3)); let u17 := of_f (fun u_h => c4195 u14 u10 u_h); R.transC u16 u17 u1
  have c4253 : R.eq 7 20 = false → False := fun a0 => let u0 := hm4100; let u1 := of_f (fun u_h => c4252 u_h a0); let u2 := of_f (fun u_h => c4244 a0 u_h); R.transC u1 (R.symm 13 19 u2) u0
  exact let u0 := hm3997; let u1 := hm3999; let u2 := hm4011; let u3 := hm4063; let u4 := hm4086; let u5 := hm4089; let u6 := hm4094; let u7 := hm4114; let u8 := hm4122; let u9 := hm4140; let u10 := of_t (fun u_h => c4251 u_h); let u11 := of_f (fun u_h => c4253 u_h); let u12 := R.transF1 (R.symm 7 20 u11) u1; let u13 := R.transF1 (R.symm 7 20 u11) u7; let u14 := R.transF1 (R.symm 7 20 u11) u3; let u15 := R.transF1 (R.symm 7 20 u11) (R.symmF u0); let u16 := of_f (fun u_h => c4156 u_h u12 u13); let u17 := of_f (fun u_h => c4185 u_h u14 u15); let u18 := of_f (fun u_h => c4197 u10 u14 u_h); let u19 := R.transF1 (R.symm 0 14 u16) (R.symmF u4); let u20 := R.transF2 u17 u2; let u21 := R.transF1 (R.symm 12 19 u18) u8; c4233 u19 u21 u20

theorem bad24_74 : ¬ PathGood 2 4 (codeToTourney 7 524962) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 524962 c
  have hm3997 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4021 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4145 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm4006 : R.eq 7 19 = false := hm2_of hnomono 1 4 6 rfl
  have hm4033 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4080 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4105 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4070 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm4016 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4093 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4118 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4136 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4141 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4067 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4084 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4121 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4029 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4132 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4111 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4146 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4014 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4075 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4035 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4063 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4142 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm3994 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm3996 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm4036 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4049 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4068 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4100 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4126 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4127 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4148 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4018 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4096 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4098 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4125 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hr4000 : R.eq 14 6 = false → R.eq 14 1 = false → R.eq 14 5 = false → R.eq 6 1 = false → R.eq 6 5 = false → R.eq 1 5 = false → False := hr4_of hnorain 5 4 0 2 3 rfl
  have hr4038 : R.eq 5 4 = false → R.eq 5 7 = false → R.eq 5 19 = false → R.eq 4 7 = false → R.eq 4 19 = false → R.eq 7 19 = false → False := hr4_of hnorain 2 3 1 4 6 rfl
  have hr4045 : R.eq 4 7 = false → R.eq 4 19 = false → R.eq 4 20 = false → R.eq 7 19 = false → R.eq 7 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 3 1 4 6 5 rfl
  have hr4062 : R.eq 2 7 = false → R.eq 2 19 = false → R.eq 2 20 = false → R.eq 7 19 = false → R.eq 7 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 2 1 4 6 5 rfl
  have hr4089 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 2 = false → R.eq 19 17 = false → R.eq 19 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 5 4 6 2 1 rfl
  have hr4091 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 1 = false → R.eq 9 6 = false → R.eq 9 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 3 4 0 2 rfl
  have hr4104 : R.eq 19 17 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 6 2 1 0 rfl
  have hr4116 : R.eq 1 5 = false → R.eq 1 9 = false → R.eq 1 19 = false → R.eq 5 9 = false → R.eq 5 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 0 2 3 4 6 rfl
  have hr4117 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4129 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4137 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 6 5 3 4 2 rfl
  have hr4143 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 3 4 2 1 rfl
  have hr4144 : R.eq 19 20 = false → R.eq 19 12 = false → R.eq 19 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 4 6 5 2 3 rfl
  have hr4152 : R.eq 9 19 = false → R.eq 9 17 = false → R.eq 9 2 = false → R.eq 19 17 = false → R.eq 19 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 3 4 6 2 1 rfl
  have hr4032 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr3991 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr3992 : R.eq 5 9 = false → R.eq 5 19 = false → R.eq 5 20 = false → R.eq 9 19 = false → R.eq 9 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 2 3 4 6 5 rfl
  have hr4001 : R.eq 14 8 = false → R.eq 14 5 = false → R.eq 14 4 = false → R.eq 8 5 = false → R.eq 8 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 5 4 2 3 1 rfl
  have c4160 : R.eq 1 14 = false → R.eq 5 6 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4021; let u2 := hm4145; hr4000 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4171 : R.eq 4 19 = false → R.eq 5 7 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4033; let u2 := hm4080; hr4038 (R.symmF u2) a1 a2 u1 a0 u0
  have c4177 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4033; let u2 := hm4105; hr4045 u1 a0 a1 u0 a2 u2
  have c4189 : R.eq 2 19 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4070; let u2 := hm4105; hr4062 u1 a0 a1 u0 a2 u2
  have c4206 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4093; let u2 := hm4118; hr4089 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4208 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4136; let u2 := hm4141; hr4091 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4217 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4067; let u2 := hm4093; hr4104 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4226 : R.eq 1 9 = false → R.eq 1 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4084; let u1 := hm4121; let u2 := hm4145; hr4116 u2 a0 a1 u0 a2 u1
  have c4227 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4029; let u1 := hm4118; let u2 := hm4132; hr4117 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4233 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4105; let u1 := hm4111; let u2 := hm4146; hr4129 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4238 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4075; let u2 := hm4146; hr4137 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4241 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4035; let u2 := hm4136; hr4143 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4242 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4063; let u1 := hm4105; let u2 := hm4142; hr4144 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4247 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4093; let u2 := hm4121; hr4152 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4253 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3994; let u1 := hm3996; let u2 := hm4021; let u3 := hm4029; let u4 := hm4036; let u5 := hm4049; let u6 := hm4068; let u7 := hm4100; let u8 := hm4105; let u9 := hm4111; let u10 := hm4118; let u11 := hm4126; let u12 := hm4127; let u13 := hm4132; let u14 := hm4145; let u15 := hm4148; let u16 := R.transF1 (R.symm 13 19 a0) u12; let u17 := R.transF1 (R.symm 13 19 a0) u9; let u18 := R.transF1 (R.symm 18 20 a1) u3; let u19 := of_f (fun u_h => c4177 u17 u18 u_h); let u20 := R.transF1 (R.symm 7 20 u19) u11; let u21 := R.transF1 (R.symm 7 20 u19) (R.symmF u1); let u22 := R.transF1 a1 u0; let u23 := R.symm 14 3 (r4_2 hr4032 u10 u22 (R.symmF u13) (R.symmF u16) (R.symmF u5)); let u24 := R.transF1 (R.symm 3 14 u23) u15; let u25 := R.transF1 (R.symm 3 14 u23) (R.symmF u7); let u26 := of_f (fun u_h => c4160 u24 u_h u25); let u27 := R.symm 20 5 (r4_2 hr3991 (R.symmF u0) (R.symmF u21) (R.symmF u6) (R.symmF u25) (R.symmF u4)); R.transC (R.symm 5 6 u26) u27 u20
  have c4254 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3994; let u1 := hm4029; let u2 := hm4036; let u3 := hm4068; let u4 := hm4080; let u5 := hm4084; let u6 := hm4105; let u7 := hm4111; let u8 := hm4118; let u9 := hm4121; let u10 := hm4136; let u11 := hm4146; let u12 := of_t (fun u_h => c4253 u_h a0); let u13 := R.transF1 (R.symm 18 20 a0) u10; let u14 := R.transF1 (R.symm 18 20 a0) u1; let u15 := of_f (fun u_h => c4233 u_h u14 u12); let u16 := R.transF2 (R.symm 4 19 u15) (R.symmF u8); let u17 := R.transF1 (R.symm 4 19 u15) (R.symmF u4); let u18 := r4_2 hr3992 u5 u17 u9 u13 u6; let u19 := R.transF2 (R.symm 5 20 u18) (R.symmF u0); let u20 := R.transF1 (R.symm 5 20 u18) (R.symmF u2); let u21 := R.symm 8 4 (r4_4 hr4001 (R.symmF u3) (R.symmF u19) (R.symmF u16) (R.symmF u2) (R.symmF u4)); let u22 := of_f (fun u_h => c4238 u_h u20 u13); R.transC u21 u22 u7
  have c4255 : R.eq 5 20 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm3994; let u1 := hm4036; let u2 := hm4068; let u3 := hm4080; let u4 := hm4084; let u5 := hm4111; let u6 := hm4118; let u7 := hm4146; let u8 := R.transF1 (R.symm 5 20 a0) (R.symmF u4); let u9 := R.transF2 (R.symm 5 20 a0) (R.symmF u0); let u10 := R.transF1 (R.symm 5 20 a0) u3; let u11 := R.transF1 (R.symm 5 20 a0) (R.symmF u1); let u12 := of_f (fun u_h => c4238 u_h u11 u8); let u13 := R.transF1 u12 u5; let u14 := R.symm 14 4 (r4_2 hr4001 (R.symmF u2) (R.symmF u9) (R.symmF u1) (R.symmF u13) (R.symmF u3)); let u15 := of_f (fun u_h => c4233 u_h u10 a1); R.transC (R.symm 4 14 u14) u15 u6
  have c4256 : R.eq 5 14 = true → R.eq 5 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4049; let u2 := hm4080; let u3 := hm4084; let u4 := hm4093; let u5 := hm4096; let u6 := hm4098; let u7 := hm4100; let u8 := hm4118; let u9 := hm4121; let u10 := hm4125; let u11 := hm4132; let u12 := hm4145; let u13 := hm4148; let u14 := R.transF1 (R.symm 5 14 a0) u7; let u15 := R.transF2 (R.symm 5 14 a0) u8; let u16 := R.transF2 a0 u0; let u17 := R.symm 19 3 (r4_4 hr4032 u8 a2 (R.symmF u14) (R.symmF u11) (R.symmF u1)); let u18 := R.transF1 (R.symm 5 14 a0) (R.symmF u3); let u19 := R.transF1 (R.symm 5 14 a0) u2; let u20 := of_f (fun u_h => c4227 u19 u_h a2); let u21 := R.transF1 (R.symm 4 19 u20) u10; let u22 := of_f (fun u_h => c4242 u15 a1 u_h); let u23 := R.transF1 (R.symm 3 19 u17) u13; let u24 := R.transF1 (R.symm 12 19 u22) u6; let u25 := of_f (fun u_h => c4217 u_h u21 u24); let u26 := of_f (fun u_h => c4206 u_h u24 u16); let u27 := R.transF1 (R.symm 0 17 u25) (R.symmF u5); let u28 := R.transF2 (R.symm 2 14 u26) (R.symmF u18); let u29 := of_f (fun u_h => c4247 u28 u24 u_h); let u30 := R.transF1 u29 u27; c4226 u30 u23 u15
  have c4257 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3994; let u1 := hm3996; let u2 := hm4035; let u3 := hm4036; let u4 := hm4068; let u5 := hm4070; let u6 := hm4105; let u7 := hm4121; let u8 := hm4132; let u9 := of_t (fun u_h => c4254 u_h); let u10 := of_t (fun u_h => c4255 u_h a0); let u11 := of_t (fun u_h => c4256 u_h u10 a1); let u12 := R.symm 20 8 (r4_1 hr3991 (R.symmF u0) (R.symmF u10) (R.symmF u4) (R.symmF u11) (R.symmF u3)); let u13 := R.transF1 (R.symm 8 20 u12) u2; let u14 := R.transF1 (R.symm 8 20 u12) u1; let u15 := of_f (fun u_h => c4189 u_h u13 u14); let u16 := R.transF2 (R.symm 2 19 u15) (R.symmF u8); let u17 := R.transF2 (R.symm 2 19 u15) (R.symmF u7); let u18 := of_f (fun u_h => c4241 u17 u16 u_h); R.transC (R.symm 8 18 u18) u12 u9
  have c4258 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3994; let u1 := hm3996; let u2 := hm4021; let u3 := hm4036; let u4 := hm4049; let u5 := hm4068; let u6 := hm4100; let u7 := hm4105; let u8 := hm4111; let u9 := hm4118; let u10 := hm4126; let u11 := hm4127; let u12 := hm4132; let u13 := hm4145; let u14 := hm4148; let u15 := of_f (fun u_h => c4257 u_h a0); let u16 := R.transF1 (R.symm 13 19 u15) u11; let u17 := R.transF1 (R.symm 13 19 u15) u8; let u18 := R.symm 14 3 (r4_2 hr4032 u9 a0 (R.symmF u12) (R.symmF u16) (R.symmF u4)); let u19 := of_f (fun u_h => c4227 u_h u17 a0); let u20 := R.transF1 (R.symm 3 14 u18) u14; let u21 := R.transF1 (R.symm 3 14 u18) (R.symmF u6); let u22 := R.transF2 (R.symm 4 14 u19) u0; let u23 := of_f (fun u_h => c4160 u20 u_h u21); let u24 := of_f (fun u_h => c4177 u17 u22 u_h); let u25 := R.transF1 (R.symm 7 20 u24) (R.symmF u1); let u26 := R.symm 20 5 (r4_2 hr3991 (R.symmF u0) (R.symmF u25) (R.symmF u5) (R.symmF u21) (R.symmF u3)); let u27 := R.trans 6 5 20 (R.symm 5 6 u23) u26; R.transC u27 (R.symm 7 20 u24) u10
  have c4264 : R.eq 2 19 = true → False := fun a0 => let u0 := hm4068; let u1 := hm4121; let u2 := hm4132; let u3 := of_f (fun u_h => c4258 u_h); let u4 := R.transF1 (R.symm 14 18 u3) u0; let u5 := R.transF2 (R.symm 2 19 a0) (R.symmF u2); let u6 := R.transF2 (R.symm 2 19 a0) (R.symmF u1); c4241 u6 u5 u4
  have c4265 : R.eq 8 20 = true → False := fun a0 => let u0 := hm3996; let u1 := hm4035; let u2 := hm4070; let u3 := hm4105; let u4 := of_t (fun u_h => c4264 u_h); let u5 := R.transF1 (R.symm 8 20 a0) u1; let u6 := R.transF1 (R.symm 8 20 a0) u0; c4189 u4 u5 u6
  have c4266 : R.eq 5 14 = true → R.eq 4 19 = false → False := fun a0 a1 => let u0 := hm4018; let u1 := hm4070; let u2 := hm4080; let u3 := hm4093; let u4 := hm4118; let u5 := of_t (fun u_h => c4264 u_h); let u6 := R.transF2 a0 u0; let u7 := of_f (fun u_h => c4206 u_h u5 u6); let u8 := R.transF2 (R.symm 5 14 a0) u4; let u9 := R.transF1 (R.symm 2 14 u7) (R.symmF u1); let u10 := of_f (fun u_h => c4171 a1 u_h u8); R.transC (R.symm 5 7 u10) a0 u9
  have c4267 : R.eq 5 14 = false → False := fun a0 => let u0 := hm3994; let u1 := hm4029; let u2 := hm4036; let u3 := hm4068; let u4 := hm4080; let u5 := hm4084; let u6 := hm4111; let u7 := hm4146; let u8 := of_f (fun u_h => c4258 u_h); let u9 := R.transF1 u8 u1; let u10 := of_t (fun u_h => c4265 u_h); let u11 := R.symm 20 5 (r4_2 hr3991 (R.symmF u0) (R.symmF u10) (R.symmF u3) (R.symmF a0) (R.symmF u2)); let u12 := R.symm 8 4 (r4_4 hr4001 (R.symmF u3) (R.symmF a0) (R.symmF u9) (R.symmF u2) (R.symmF u4)); let u13 := R.transF1 (R.symm 5 20 u11) (R.symmF u5); let u14 := R.transF2 u12 u6; c4238 u14 u10 u13
  exact let u0 := hm3997; let u1 := hm4018; let u2 := hm4093; let u3 := hm4096; let u4 := hm4118; let u5 := hm4125; let u6 := hm4136; let u7 := hm4141; let u8 := hm4145; let u9 := of_f (fun u_h => c4258 u_h); let u10 := R.transF1 (R.symm 14 18 u9) u0; let u11 := R.transF1 u9 u6; let u12 := of_t (fun u_h => c4264 u_h); let u13 := of_f (fun u_h => c4267 u_h); let u14 := of_f (fun u_h => c4266 u13 u_h); let u15 := R.transF1 (R.symm 5 14 u13) u8; let u16 := R.transF2 u13 u1; let u17 := R.transF1 (R.symm 4 19 u14) u5; let u18 := R.transF1 (R.symm 14 18 u9) u15; let u19 := of_f (fun u_h => c4206 u_h u12 u16); let u20 := of_f (fun u_h => c4217 u_h u17 u12); let u21 := of_f (fun u_h => c4208 u_h u18 u10); let u22 := R.transF2 (R.symm 2 14 u19) (R.symmF u11); let u23 := R.transF1 (R.symm 0 17 u20) (R.symmF u3); let u24 := R.transF2 u21 u23; c4247 u22 u12 u24

theorem bad24_75 : ¬ PathGood 2 4 (codeToTourney 7 525984) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 525984 c
  have hm4022 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm4109 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4175 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4025 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4118 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4149 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4014 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm4112 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm4128 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4035 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm4100 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4153 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4012 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4170 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm4046 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4141 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4187 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4049 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4080 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4179 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4033 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4085 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4137 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4168 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4064 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4023 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4106 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm4159 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4171 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4042 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4169 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4021 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4001 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm4015 : R.eq 7 19 = false := hm2_of hnomono 1 4 6 rfl
  have hm4162 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4048 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4084 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4105 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4002 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4091 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm4127 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4202 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hr4032 : R.eq 5 9 = false → R.eq 5 6 = false → R.eq 5 10 = false → R.eq 9 6 = false → R.eq 9 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 2 3 4 0 5 rfl
  have hr4044 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 5 = false → R.eq 19 17 = false → R.eq 19 5 = false → R.eq 17 5 = false → False := hr4_of hnorain 5 4 6 2 3 rfl
  have hr4052 : R.eq 5 3 = false → R.eq 5 10 = false → R.eq 5 14 = false → R.eq 3 10 = false → R.eq 3 14 = false → R.eq 10 14 = false → False := hr4_of hnorain 2 3 0 5 4 rfl
  have hr4053 : R.eq 10 13 = false → R.eq 10 9 = false → R.eq 10 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 0 5 3 4 6 rfl
  have hr4059 : R.eq 19 17 = false → R.eq 19 1 = false → R.eq 19 10 = false → R.eq 17 1 = false → R.eq 17 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 4 6 2 0 5 rfl
  have hr4076 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 7 = false → R.eq 13 4 = false → R.eq 13 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 6 5 3 1 4 rfl
  have hr4087 : R.eq 8 5 = false → R.eq 8 3 = false → R.eq 8 10 = false → R.eq 5 3 = false → R.eq 5 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 4 2 3 0 5 rfl
  have hr4088 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 9 = false → R.eq 12 5 = false → R.eq 12 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 6 5 2 3 4 rfl
  have hr4089 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4093 : R.eq 19 20 = false → R.eq 19 12 = false → R.eq 19 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 4 6 5 2 0 rfl
  have hr4097 : R.eq 18 3 = false → R.eq 18 10 = false → R.eq 18 14 = false → R.eq 3 10 = false → R.eq 3 14 = false → R.eq 10 14 = false → False := hr4_of hnorain 6 3 0 5 4 rfl
  have hr4101 : R.eq 10 13 = false → R.eq 10 4 = false → R.eq 10 7 = false → R.eq 13 4 = false → R.eq 13 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 0 5 3 1 4 rfl
  have hr4115 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 2 = false → R.eq 19 17 = false → R.eq 19 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 5 4 6 2 1 rfl
  have hr4117 : R.eq 4 0 = false → R.eq 4 10 = false → R.eq 4 14 = false → R.eq 0 10 = false → R.eq 0 14 = false → R.eq 10 14 = false → False := hr4_of hnorain 3 1 0 5 4 rfl
  have hr4146 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 10 = false → R.eq 9 6 = false → R.eq 9 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 6 3 4 0 5 rfl
  have hr4147 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4165 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 3 4 2 0 rfl
  have hr4204 : R.eq 19 18 = false → R.eq 19 3 = false → R.eq 19 10 = false → R.eq 18 3 = false → R.eq 18 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 4 6 3 0 5 rfl
  have hr4045 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr3993 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr4006 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 6 5 3 0 rfl
  have hr4011 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 7 = false → R.eq 12 2 = false → R.eq 12 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 6 5 2 1 4 rfl
  have hr4028 : R.eq 10 12 = false → R.eq 10 2 = false → R.eq 10 7 = false → R.eq 12 2 = false → R.eq 12 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 0 5 2 1 4 rfl
  have c4215 : R.eq 5 6 = false → R.eq 5 10 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4109; let u2 := hm4175; hr4032 u1 a0 a1 (R.symmF u2) a2 u0
  have c4220 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4118; let u2 := hm4149; hr4044 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4223 : R.eq 3 14 = false → R.eq 5 10 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4112; let u2 := hm4128; hr4052 (R.symmF u2) a1 a2 u1 a0 u0
  have c4224 : R.eq 9 10 = false → R.eq 10 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4100; let u2 := hm4153; hr4053 u0 (R.symmF a0) a1 (R.symmF u1) a2 u2
  have c4229 : R.eq 1 19 = false → R.eq 10 17 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4118; let u2 := hm4170; hr4059 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4242 : R.eq 4 20 = false → R.eq 7 13 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4046; let u1 := hm4141; let u2 := hm4187; hr4076 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4247 : R.eq 3 8 = false → R.eq 5 10 = false → R.eq 8 10 = false → False := fun a0 a1 a2 => let u0 := hm4049; let u1 := hm4112; let u2 := hm4128; hr4087 (R.symmF u0) (R.symmF a0) a2 (R.symmF u2) a1 u1
  have c4248 : R.eq 5 20 = false → R.eq 9 12 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4080; let u1 := hm4109; let u2 := hm4179; hr4088 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4249 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4033; let u2 := hm4085; hr4089 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4252 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4080; let u1 := hm4137; let u2 := hm4168; hr4093 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4255 : R.eq 3 14 = false → R.eq 10 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4064; let u2 := hm4112; hr4097 (R.symmF u1) (R.symmF a1) (R.symmF a2) u2 a0 u0
  have c4258 : R.eq 4 10 = false → R.eq 7 10 = false → R.eq 7 13 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4046; let u2 := hm4141; hr4101 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4267 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4118; let u2 := hm4149; hr4115 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4269 : R.eq 0 14 = false → R.eq 4 10 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4106; let u2 := hm4159; hr4117 (R.symmF u2) a1 a2 u1 a0 u0
  have c4291 : R.eq 6 18 = false → R.eq 9 10 = false → R.eq 10 18 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4171; let u2 := hm4175; hr4146 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) a1 u0
  have c4292 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4042; let u1 := hm4149; let u2 := hm4169; hr4147 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4305 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4033; let u2 := hm4171; hr4165 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4335 : R.eq 3 19 = false → R.eq 10 18 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4064; let u1 := hm4112; let u2 := hm4169; hr4204 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4337 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4001; let u2 := hm4012; let u3 := hm4014; let u4 := hm4015; let u5 := hm4035; let u6 := hm4049; let u7 := hm4064; let u8 := hm4085; let u9 := hm4118; let u10 := hm4128; let u11 := hm4137; let u12 := hm4141; let u13 := hm4149; let u14 := hm4162; let u15 := hm4169; let u16 := hm4170; let u17 := hm4187; let u18 := R.transF1 (R.symm 13 19 a0) u14; let u19 := R.transF1 (R.symm 13 19 a0) u5; let u20 := R.transF1 (R.symm 13 19 a0) u12; let u21 := R.transF1 a0 u4; let u22 := R.transF1 a1 u0; let u23 := R.symm 14 3 (r4_2 hr4045 u13 u22 (R.symmF u15) (R.symmF u18) (R.symmF u7)); let u24 := of_f (fun u_h => c4292 u_h u20 u22); let u25 := R.transF1 (R.symm 3 14 u23) (R.symmF u10); let u26 := R.transF2 (R.symm 4 14 u24) u0; let u27 := of_f (fun u_h => c4242 u26 u21 u_h); let u28 := R.transF1 (R.symm 7 20 u27) (R.symmF u1); let u29 := R.symm 20 5 (r4_2 hr3993 (R.symmF u0) (R.symmF u28) (R.symmF u8) (R.symmF u25) (R.symmF u6)); let u30 := R.transF2 (R.symm 5 20 u29) (R.symmF u11); let u31 := of_f (fun u_h => c4220 u25 u30 u_h); let u32 := R.transF1 u31 u2; let u33 := R.transF1 (R.symm 14 17 u31) u3; let u34 := of_f (fun u_h => c4249 u32 u_h u28); let u35 := of_f (fun u_h => c4229 u_h u33 u19); R.transC (R.symm 1 19 u35) u34 u11
  have c4338 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3997; let u1 := hm4021; let u2 := hm4025; let u3 := hm4042; let u4 := hm4048; let u5 := hm4064; let u6 := hm4084; let u7 := hm4100; let u8 := hm4105; let u9 := hm4109; let u10 := hm4112; let u11 := hm4118; let u12 := hm4128; let u13 := hm4137; let u14 := hm4149; let u15 := hm4153; let u16 := hm4159; let u17 := hm4162; let u18 := hm4187; let u19 := of_t (fun u_h => c4337 u_h a0); let u20 := R.transF1 (R.symm 18 20 a0) u5; let u21 := R.symm 19 3 (r4_2 hr4006 u13 (R.symmF u19) (R.symmF u18) (R.symmF u20) (R.symmF u17)); let u22 := R.transF1 (R.symm 3 19 u21) (R.symmF u10); let u23 := R.transF1 a0 u0; let u24 := R.transF2 (R.symm 3 19 u21) (R.symmF u14); let u25 := of_f (fun u_h => c4255 u24 u_h u23); let u26 := R.transF1 u25 u3; let u27 := of_f (fun u_h => c4224 u_h u22 u19); let u28 := R.transF1 (R.symm 9 10 u27) u9; let u29 := R.transF1 (R.symm 9 10 u27) u1; let u30 := of_f (fun u_h => c4223 u24 u28 u_h); let u31 := of_f (fun u_h => c4247 u_h u28 u29); let u32 := R.transF1 (R.symm 5 14 u30) u8; let u33 := R.transF2 u30 u2; let u34 := R.trans 8 3 19 (R.symm 3 8 u31) u21; let u35 := of_f (fun u_h => c4269 u_h u26 u32); let u36 := R.transF1 (R.symm 8 19 u34) u4; let u37 := R.transF1 (R.symm 0 14 u35) (R.symmF u6); c4267 u37 u36 u33
  have c4339 : R.eq 5 20 = true → R.eq 14 17 = false → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4118; let u2 := hm4137; let u3 := hm4149; let u4 := R.transF2 (R.symm 5 20 a0) (R.symmF u2); let u5 := R.transF2 (R.symm 5 20 a0) (R.symmF u0); c4220 u5 u4 a1
  have c4340 : R.eq 5 14 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4002; let u1 := hm4014; let u2 := hm4021; let u3 := hm4025; let u4 := hm4042; let u5 := hm4048; let u6 := hm4064; let u7 := hm4084; let u8 := hm4105; let u9 := hm4109; let u10 := hm4112; let u11 := hm4118; let u12 := hm4128; let u13 := hm4149; let u14 := hm4159; let u15 := hm4169; let u16 := hm4175; let u17 := R.transF2 a0 u3; let u18 := R.transF1 (R.symm 5 14 a0) u12; let u19 := R.transF2 (R.symm 5 14 a0) (R.symmF u0); let u20 := R.transF2 (R.symm 5 14 a0) (R.symmF u1); let u21 := R.transF1 (R.symm 5 14 a0) u8; let u22 := of_f (fun u_h => c4255 u18 u_h a1); let u23 := R.transF1 u22 u4; let u24 := of_f (fun u_h => c4269 u_h u23 u21); let u25 := R.transF1 (R.symm 0 14 u24) (R.symmF u7); let u26 := of_f (fun u_h => c4267 u25 u_h u17); let u27 := R.transF1 (R.symm 2 19 u26) (R.symmF u5); let u28 := R.symm 19 3 (r4_4 hr4045 u13 a1 (R.symmF u18) (R.symmF u15) (R.symmF u6)); let u29 := R.transF2 (R.symm 3 19 u28) (R.symmF u27); let u30 := of_f (fun u_h => c4247 u29 u20 u_h); let u31 := R.transF1 (R.symm 8 10 u30) (R.symmF u2); c4215 u19 u20 u31
  have c4341 : R.eq 14 17 = false → R.eq 5 14 = false → R.eq 13 19 = false → False := fun a0 a1 _ => let u0 := hm3997; let u1 := hm4001; let u2 := hm4015; let u3 := hm4021; let u4 := hm4033; let u5 := hm4048; let u6 := hm4049; let u7 := hm4080; let u8 := hm4085; let u9 := hm4091; let u10 := hm4109; let u11 := hm4127; let u12 := hm4137; let u13 := hm4168; let u14 := hm4169; let u15 := hm4171; let u16 := hm4179; let u17 := of_t (fun u_h => c4338 u_h); let u18 := of_t (fun u_h => c4339 u_h a0); let u19 := R.symm 20 8 (r4_1 hr3993 (R.symmF u0) (R.symmF u18) (R.symmF u8) (R.symmF a1) (R.symmF u6)); let u20 := R.transF1 (R.symm 8 20 u19) u4; let u21 := R.transF2 (R.symm 8 20 u19) (R.symmF u17); let u22 := R.transF1 (R.symm 8 20 u19) (R.symmF u3); let u23 := R.transF1 (R.symm 8 20 u19) u5; let u24 := R.transF1 (R.symm 8 20 u19) u1; let u25 := of_f (fun u_h => c4248 u18 u_h u22); let u26 := R.symm 12 7 (r4_4 hr4011 (R.symmF u7) (R.symmF u23) (R.symmF u24) (R.symmF u11) u9); let u27 := R.transF1 u25 u13; let u28 := R.transF2 u26 u2; let u29 := of_f (fun u_h => c4305 u27 u_h u21); let u30 := of_f (fun u_h => c4252 u_h u20 u28); R.transC (R.symm 1 18 u29) u30 u14
  have c4342 : R.eq 5 20 = false → R.eq 5 14 = false → R.eq 13 19 = false → False := fun a0 a1 _ => let u0 := hm3997; let u1 := hm4001; let u2 := hm4015; let u3 := hm4021; let u4 := hm4033; let u5 := hm4048; let u6 := hm4049; let u7 := hm4080; let u8 := hm4085; let u9 := hm4091; let u10 := hm4109; let u11 := hm4127; let u12 := hm4137; let u13 := hm4168; let u14 := hm4169; let u15 := hm4171; let u16 := hm4179; let u17 := of_t (fun u_h => c4338 u_h); let u18 := R.symm 20 8 (r4_1 hr3993 (R.symmF u0) (R.symmF a0) (R.symmF u8) (R.symmF a1) (R.symmF u6)); let u19 := R.transF1 (R.symm 8 20 u18) u4; let u20 := R.transF2 (R.symm 8 20 u18) (R.symmF u17); let u21 := R.transF1 (R.symm 8 20 u18) (R.symmF u3); let u22 := R.transF1 (R.symm 8 20 u18) u5; let u23 := R.transF1 (R.symm 8 20 u18) u1; let u24 := of_f (fun u_h => c4248 a0 u_h u21); let u25 := R.symm 12 7 (r4_4 hr4011 (R.symmF u7) (R.symmF u22) (R.symmF u23) (R.symmF u11) u9); let u26 := R.transF2 u25 u2; let u27 := of_f (fun u_h => c4252 u_h u19 u26); let u28 := R.transF2 (R.symm 1 19 u27) (R.symmF u14); let u29 := of_f (fun u_h => c4305 u_h u28 u20); R.transC u29 u24 u13
  have c4343 : R.eq 13 19 = false → R.eq 5 14 = false → False := fun a0 a1 => let u0 := hm4012; let u1 := hm4014; let u2 := hm4049; let u3 := hm4112; let u4 := hm4118; let u5 := hm4128; let u6 := hm4137; let u7 := hm4162; let u8 := hm4170; let u9 := hm4187; let u10 := of_f (fun u_h => c4342 u_h a1 a0); let u11 := of_f (fun u_h => c4341 u_h a1 a0); let u12 := R.transF1 (R.symm 5 20 u10) u5; let u13 := R.transF1 (R.symm 5 20 u10) (R.symmF u2); let u14 := R.transF1 u11 u0; let u15 := R.transF1 (R.symm 14 17 u11) u1; let u16 := R.symm 19 3 (r4_2 hr4006 u6 (R.symmF a0) (R.symmF u9) (R.symmF u12) (R.symmF u7)); let u17 := of_f (fun u_h => c4249 u14 u_h u13); let u18 := R.transF1 (R.symm 3 19 u16) (R.symmF u3); let u19 := of_f (fun u_h => c4229 u_h u15 u18); R.transC (R.symm 1 19 u19) u17 u6
  have c4344 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3997; let u1 := hm4015; let u2 := hm4035; let u3 := hm4042; let u4 := hm4141; let u5 := hm4149; let u6 := hm4162; let u7 := hm4169; let u8 := hm4187; let u9 := of_t (fun u_h => c4338 u_h); let u10 := of_t (fun u_h => c4340 u_h a0); let u11 := of_f (fun u_h => c4343 u_h u10); let u12 := R.transF1 (R.symm 13 19 u11) u6; let u13 := R.transF1 (R.symm 13 19 u11) u2; let u14 := of_f (fun u_h => c4335 u12 u_h u13); let u15 := R.transF1 (R.symm 13 19 u11) u4; let u16 := R.transF1 u11 u1; let u17 := R.transF2 (R.symm 10 18 u14) u9; let u18 := R.transF1 u14 u3; let u19 := of_f (fun u_h => c4292 u_h u15 a0); let u20 := of_f (fun u_h => c4258 u18 u_h u16); let u21 := R.transF2 (R.symm 4 14 u19) u0; let u22 := R.transF2 (R.symm 7 10 u20) u17; c4242 u21 u16 u22
  exact let u0 := hm4002; let u1 := hm4014; let u2 := hm4015; let u3 := hm4021; let u4 := hm4023; let u5 := hm4025; let u6 := hm4042; let u7 := hm4046; let u8 := hm4048; let u9 := hm4064; let u10 := hm4084; let u11 := hm4085; let u12 := hm4091; let u13 := hm4109; let u14 := hm4112; let u15 := hm4118; let u16 := hm4127; let u17 := hm4128; let u18 := hm4137; let u19 := hm4149; let u20 := hm4153; let u21 := hm4159; let u22 := hm4168; let u23 := hm4169; let u24 := hm4170; let u25 := hm4171; let u26 := hm4175; let u27 := hm4202; let u28 := of_t (fun u_h => c4338 u_h); let u29 := of_f (fun u_h => c4344 u_h); let u30 := R.transF1 u29 u9; let u31 := R.transF1 (R.symm 14 18 u29) u0; let u32 := R.transF1 (R.symm 14 18 u29) u1; let u33 := R.transF1 (R.symm 14 18 u29) u11; let u34 := R.transF1 u29 u6; let u35 := of_f (fun u_h => c4291 u31 u_h u32); let u36 := R.transF1 u35 u24; let u37 := R.transF2 u35 u20; let u38 := R.transF1 (R.symm 9 10 u35) u13; let u39 := R.transF1 (R.symm 9 10 u35) u3; let u40 := of_f (fun u_h => c4305 u36 u_h u33); let u41 := of_f (fun u_h => c4335 u_h u32 u37); let u42 := of_f (fun u_h => c4247 u_h u38 u39); let u43 := of_f (fun u_h => c4223 u30 u38 u_h); let u44 := R.transF2 (R.symm 1 18 u40) u28; let u45 := R.transF2 (R.symm 1 18 u40) u23; let u46 := R.trans 8 3 19 (R.symm 3 8 u42) u41; let u47 := R.transF2 u43 u5; let u48 := of_f (fun u_h => c4252 u45 u44 u_h); let u49 := of_f (fun u_h => c4229 u45 u_h u37); let u50 := R.transF1 (R.symm 8 19 u46) u8; let u51 := R.transF1 u48 u2; let u52 := R.transF1 u49 u4; let u53 := of_f (fun u_h => c4267 u_h u50 u47); let u54 := R.symm 10 7 (r4_2 hr4028 u27 (R.symmF u52) (R.symmF u16) (R.symmF u51) u12); let u55 := R.transF1 (R.symm 2 14 u53) u10; let u56 := R.transF1 (R.symm 7 10 u54) u7; c4269 u55 u56 u34

theorem bad24_76 : ¬ PathGood 2 4 (codeToTourney 7 526881) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 526881 c
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4001 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4162 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4024 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4094 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4143 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4055 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4080 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4154 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4104 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4142 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4004 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4090 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4095 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm3995 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4013 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4141 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4089 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4146 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4149 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4122 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4124 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4019 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4060 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4071 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4126 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4111 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4158 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4014 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4076 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4040 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4096 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4112 : R.eq 0 11 = false := hm2_of hnomono 0 1 5 rfl
  have hm4132 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4151 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4028 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4088 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4144 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr4026 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 5 4 0 1 rfl
  have hr4058 : R.eq 19 18 = false → R.eq 19 4 = false → R.eq 19 11 = false → R.eq 18 4 = false → R.eq 18 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 4 6 3 1 5 rfl
  have hr4059 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 9 = false → R.eq 12 5 = false → R.eq 12 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 6 5 2 3 4 rfl
  have hr4064 : R.eq 19 20 = false → R.eq 19 12 = false → R.eq 19 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 4 6 5 2 0 rfl
  have hr4072 : R.eq 19 17 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 6 2 0 1 rfl
  have hr4079 : R.eq 17 2 = false → R.eq 17 11 = false → R.eq 17 13 = false → R.eq 2 11 = false → R.eq 2 13 = false → R.eq 11 13 = false → False := hr4_of hnorain 6 2 1 5 3 rfl
  have hr4108 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 11 = false → R.eq 9 7 = false → R.eq 9 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 6 3 4 1 5 rfl
  have hr4113 : R.eq 11 14 = false → R.eq 11 19 = false → R.eq 11 17 = false → R.eq 14 19 = false → R.eq 14 17 = false → R.eq 19 17 = false → False := hr4_of hnorain 1 5 4 6 2 rfl
  have hr4115 : R.eq 18 4 = false → R.eq 18 11 = false → R.eq 18 14 = false → R.eq 4 11 = false → R.eq 4 14 = false → R.eq 11 14 = false → False := hr4_of hnorain 6 3 1 5 4 rfl
  have hr4118 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 4 2 0 1 rfl
  have hr4070 : R.eq 4 11 = false → R.eq 4 14 = false → R.eq 4 19 = false → R.eq 11 14 = false → R.eq 11 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 1 5 4 6 rfl
  have hr4123 : R.eq 11 13 = false → R.eq 11 9 = false → R.eq 11 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 1 5 3 4 6 rfl
  have hr4135 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4148 : R.eq 17 5 = false → R.eq 17 4 = false → R.eq 17 11 = false → R.eq 5 4 = false → R.eq 5 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 6 2 3 1 5 rfl
  have hr4159 : R.eq 4 11 = false → R.eq 4 14 = false → R.eq 4 6 = false → R.eq 11 14 = false → R.eq 11 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 1 5 4 0 rfl
  have hr4163 : R.eq 12 5 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 5 9 = false → R.eq 5 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 5 2 3 4 6 rfl
  have hr3992 : R.eq 19 18 = false → R.eq 19 3 = false → R.eq 19 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 4 6 3 0 1 rfl
  have hr4034 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 0 = false → R.eq 9 6 = false → R.eq 9 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 3 4 0 1 rfl
  have c4173 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4001; let u2 := hm4162; hr4026 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4190 : R.eq 4 19 = false → R.eq 11 18 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4094; let u2 := hm4143; hr4058 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4191 : R.eq 5 20 = false → R.eq 9 12 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4055; let u1 := hm4080; let u2 := hm4154; hr4059 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4195 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4055; let u1 := hm4104; let u2 := hm4142; hr4064 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4199 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4090; let u2 := hm4095; hr4072 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4204 : R.eq 2 13 = false → R.eq 11 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4013; let u2 := hm4141; hr4079 (R.symmF u1) (R.symmF a1) (R.symmF a2) u0 a0 u2
  have c4220 : R.eq 7 18 = false → R.eq 9 11 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm4089; let u1 := hm4146; let u2 := hm4149; hr4108 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4223 : R.eq 11 17 = false → R.eq 11 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4090; let u1 := hm4122; let u2 := hm4124; hr4113 u1 a1 a0 u2 a2 (R.symmF u0)
  have c4225 : R.eq 4 14 = false → R.eq 11 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4094; let u2 := hm4122; hr4115 (R.symmF u0) (R.symmF a1) (R.symmF a2) u1 a0 u2
  have c4228 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4060; let u2 := hm4095; hr4118 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4231 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4094; let u1 := hm4122; let u2 := hm4124; let u3 := hm4143; let u4 := r4_4 hr4070 u0 a0 a1 u1 u2; let u5 := R.transF2 (R.symm 11 19 u4) (R.symmF u3); c4225 a0 u5 a2
  have c4232 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4071; let u1 := hm4126; let u2 := hm4141; hr4123 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4241 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4104; let u1 := hm4111; let u2 := hm4158; hr4135 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4249 : R.eq 4 17 = false → R.eq 5 11 = false → R.eq 11 17 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4076; let u2 := hm4094; hr4148 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c4255 : R.eq 4 6 = false → R.eq 6 11 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4094; let u2 := hm4122; hr4159 u1 a2 a0 u2 (R.symmF a1) (R.symmF u0)
  have c4258 : R.eq 5 19 = false → R.eq 9 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4080; let u1 := hm4126; let u2 := hm4154; hr4163 (R.symmF u2) (R.symmF a1) a2 u0 a0 u1
  have c4262 : R.eq 17 20 = true → R.eq 1 19 = false → R.eq 4 19 = false → R.eq 4 20 = false → False := fun a0 a1 a2 a3 => let u0 := hm4004; let u1 := hm4014; let u2 := hm4040; let u3 := hm4080; let u4 := hm4094; let u5 := hm4096; let u6 := hm4104; let u7 := hm4112; let u8 := hm4124; let u9 := hm4126; let u10 := hm4132; let u11 := hm4141; let u12 := hm4142; let u13 := hm4143; let u14 := hm4151; let u15 := hm4154; let u16 := hm4158; let u17 := hm4162; let u18 := of_f (fun u_h => c4241 a2 a3 u_h); let u19 := R.transF1 (R.symm 13 19 u18) u10; let u20 := R.transF1 (R.symm 13 19 u18) u11; let u21 := of_f (fun u_h => c4190 a2 u_h u20); let u22 := R.transF1 (R.symm 11 18 u21) u7; let u23 := R.symm 19 0 (r4_2 hr3992 (R.symmF u13) (R.symmF u19) (R.symmF u2) (R.symmF u22) (R.symmF u5)); let u24 := R.transF2 (R.symm 0 19 u23) u6; let u25 := R.transF2 (R.symm 0 19 u23) (R.symmF u8); let u26 := of_f (fun u_h => c4173 u25 u24 u_h); let u27 := R.transF1 (R.symm 17 20 a0) u0; let u28 := R.transF1 (R.symm 17 20 a0) u1; let u29 := R.transF1 (R.symm 6 20 u26) (R.symmF u14); let u30 := of_f (fun u_h => c4195 a1 u27 u_h); let u31 := of_f (fun u_h => c4191 u28 u_h u29); R.transC u31 u30 u9
  have c4263 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4024; let u2 := hm4028; let u3 := hm4040; let u4 := hm4090; let u5 := hm4094; let u6 := hm4095; let u7 := hm4096; let u8 := hm4111; let u9 := hm4112; let u10 := hm4122; let u11 := hm4124; let u12 := hm4132; let u13 := hm4141; let u14 := hm4143; let u15 := R.transF1 (R.symm 13 19 a0) u12; let u16 := R.transF1 (R.symm 13 19 a0) u8; let u17 := R.transF1 (R.symm 13 19 a0) u13; let u18 := R.transF1 (R.symm 18 20 a1) u1; let u19 := of_f (fun u_h => c4190 u16 u_h u17); let u20 := R.transF1 (R.symm 11 18 u19) u9; let u21 := R.symm 19 0 (r4_2 hr3992 (R.symmF u14) (R.symmF u15) (R.symmF u3) (R.symmF u20) (R.symmF u7)); let u22 := R.transF2 (R.symm 0 19 u21) (R.symmF u11); let u23 := R.transF2 (R.symm 13 19 a0) (R.symmF u4); let u24 := R.trans 11 18 20 u19 a1; let u25 := R.transF1 (R.symm 0 19 u21) (R.symmF u6); let u26 := R.trans 0 19 13 u21 (R.symm 13 19 a0); let u27 := of_t (fun u_h => c4262 u_h u25 u16 u18); let u28 := R.transF2 (R.symm 11 20 u24) (R.symmF u27); let u29 := of_f (fun u_h => c4223 u28 u17 u_h); let u30 := of_f (fun u_h => c4204 u_h u28 u23); let u31 := R.transF1 u29 u0; let u32 := R.trans 0 13 2 u26 (R.symm 2 13 u30); let u33 := of_f (fun u_h => c4228 u_h u22 u31); R.transC (R.symm 0 2 u32) u33 u2
  have c4264 : R.eq 18 20 = true → False := fun a0 => let u0 := hm4024; let u1 := hm4076; let u2 := hm4080; let u3 := hm4088; let u4 := hm4090; let u5 := hm4094; let u6 := hm4095; let u7 := hm4112; let u8 := hm4124; let u9 := hm4126; let u10 := hm4141; let u11 := hm4142; let u12 := hm4151; let u13 := hm4158; let u14 := hm4162; let u15 := of_t (fun u_h => c4263 u_h a0); let u16 := R.transF1 (R.symm 18 20 a0) u0; let u17 := of_f (fun u_h => c4241 u_h u16 u15); let u18 := R.transF2 (R.symm 4 19 u17) (R.symmF u8); let u19 := R.transF2 (R.symm 4 19 u17) (R.symmF u4); let u20 := R.transF1 (R.symm 4 19 u17) (R.symmF u1); let u21 := R.transF1 (R.symm 4 19 u17) (R.symmF u5); let u22 := of_f (fun u_h => c4232 u_h u21 u15); let u23 := R.transF1 (R.symm 9 11 u22) u12; let u24 := R.transF1 (R.symm 9 11 u22) u2; let u25 := R.transF2 (R.symm 9 11 u22) u3; let u26 := of_f (fun u_h => c4255 u_h u23 u18); let u27 := of_f (fun u_h => c4249 u19 u24 u_h); let u28 := of_f (fun u_h => c4258 u20 u25 u_h); let u29 := R.transF1 u26 u14; let u30 := R.transF1 (R.symm 11 17 u27) u7; let u31 := R.transF1 (R.symm 12 19 u28) u11; let u32 := R.transF1 (R.symm 4 19 u17) u29; c4199 u30 u32 u31
  have c4265 : R.eq 4 19 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4076; let u1 := hm4080; let u2 := hm4088; let u3 := hm4090; let u4 := hm4094; let u5 := hm4095; let u6 := hm4112; let u7 := hm4124; let u8 := hm4126; let u9 := hm4141; let u10 := hm4142; let u11 := hm4151; let u12 := hm4162; let u13 := R.transF2 (R.symm 4 19 a0) (R.symmF u7); let u14 := R.transF2 (R.symm 4 19 a0) (R.symmF u3); let u15 := R.transF1 (R.symm 4 19 a0) (R.symmF u0); let u16 := R.transF1 (R.symm 4 19 a0) (R.symmF u4); let u17 := of_f (fun u_h => c4232 u_h u16 a1); let u18 := R.transF1 (R.symm 9 11 u17) u11; let u19 := R.transF1 (R.symm 9 11 u17) u1; let u20 := R.transF2 (R.symm 9 11 u17) u2; let u21 := of_f (fun u_h => c4255 u_h u18 u13); let u22 := of_f (fun u_h => c4249 u14 u19 u_h); let u23 := of_f (fun u_h => c4258 u15 u20 u_h); let u24 := R.transF1 u21 u12; let u25 := R.transF1 (R.symm 11 17 u22) u6; let u26 := R.transF1 (R.symm 12 19 u23) u10; let u27 := R.transF1 (R.symm 4 19 a0) u24; c4199 u25 u27 u26
  have c4266 : R.eq 4 14 = false → R.eq 4 19 = false → False := fun a0 a1 => let u0 := hm4094; let u1 := hm4122; let u2 := hm4124; let u3 := hm4126; let u4 := hm4143; let u5 := hm4144; let u6 := hm4146; let u7 := hm4149; let u8 := r4_4 hr4070 u0 a0 a1 u1 u2; let u9 := of_f (fun u_h => c4231 a0 a1 u_h); let u10 := R.transF2 (R.symm 11 19 u8) (R.symmF u4); let u11 := R.transF1 u8 u3; let u12 := R.transF1 (R.symm 14 18 u9) u5; c4220 u12 u11 u10
  have c4267 : R.eq 4 19 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4158; let u2 := of_f (fun u_h => c4241 a0 u_h a1); let u3 := of_f (fun u_h => c4266 u_h a0); R.transC (R.symm 4 14 u3) u2 u0
  have c4268 : R.eq 13 19 = false → False := fun a0 => let u0 := of_t (fun u_h => c4265 u_h a0); c4267 u0 a0
  exact let u0 := hm4040; let u1 := hm4094; let u2 := hm4096; let u3 := hm4104; let u4 := hm4111; let u5 := hm4112; let u6 := hm4124; let u7 := hm4126; let u8 := hm4132; let u9 := hm4141; let u10 := hm4143; let u11 := hm4146; let u12 := hm4151; let u13 := hm4162; let u14 := of_t (fun u_h => c4264 u_h); let u15 := of_f (fun u_h => c4268 u_h); let u16 := R.transF1 (R.symm 13 19 u15) u8; let u17 := R.transF1 (R.symm 13 19 u15) u4; let u18 := R.transF1 (R.symm 13 19 u15) u9; let u19 := of_f (fun u_h => c4190 u17 u_h u18); let u20 := R.transF1 (R.symm 11 18 u19) u5; let u21 := R.symm 19 0 (r4_2 hr3992 (R.symmF u10) (R.symmF u16) (R.symmF u0) (R.symmF u20) (R.symmF u2)); let u22 := R.transF2 (R.symm 0 19 u21) u3; let u23 := R.transF2 (R.symm 0 19 u21) (R.symmF u6); let u24 := R.transF2 (R.symm 0 19 u21) (R.symmF u7); let u25 := of_f (fun u_h => c4173 u23 u22 u_h); let u26 := R.symm 18 6 (r4_1 hr4034 (R.symmF u11) (R.symmF u20) (R.symmF u12) (R.symmF u24) (R.symmF u13)); R.transC (R.symm 6 18 u26) u25 u14

theorem bad24_77 : ¬ PathGood 2 4 (codeToTourney 7 526882) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 526882 c
  have hm4006 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4032 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4168 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm4008 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4096 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4153 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm3996 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4020 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4037 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4040 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4066 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4067 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4102 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4103 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4130 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4132 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4133 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4137 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4149 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4151 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4156 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4159 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4023 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4147 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4119 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4078 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4134 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4113 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4169 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4002 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm4054 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4000 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4025 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4052 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4097 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4109 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4141 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4172 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4182 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hr4010 : R.eq 14 6 = false → R.eq 14 1 = false → R.eq 14 5 = false → R.eq 6 1 = false → R.eq 6 5 = false → R.eq 1 5 = false → False := hr4_of hnorain 5 4 0 2 3 rfl
  have hr4043 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 3 4 1 0 rfl
  have hr4099 : R.eq 11 14 = false → R.eq 11 19 = false → R.eq 11 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 1 5 4 6 3 rfl
  have hr4116 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 11 = false → R.eq 9 7 = false → R.eq 9 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 6 3 4 1 5 rfl
  have hr4170 : R.eq 4 11 = false → R.eq 4 14 = false → R.eq 4 6 = false → R.eq 11 14 = false → R.eq 11 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 1 5 4 0 rfl
  have hr4165 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 3 4 2 1 rfl
  have hr4018 : R.eq 18 4 = false → R.eq 18 0 = false → R.eq 18 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 3 1 0 2 rfl
  have hr4085 : R.eq 17 2 = false → R.eq 17 11 = false → R.eq 17 13 = false → R.eq 2 11 = false → R.eq 2 13 = false → R.eq 11 13 = false → False := hr4_of hnorain 6 2 1 5 3 rfl
  have hr4125 : R.eq 13 4 = false → R.eq 13 0 = false → R.eq 13 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 3 1 0 2 rfl
  have hr4129 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4131 : R.eq 11 13 = false → R.eq 11 9 = false → R.eq 11 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 1 5 3 4 6 rfl
  have hr4143 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4166 : R.eq 9 19 = false → R.eq 9 16 = false → R.eq 9 11 = false → R.eq 19 16 = false → R.eq 19 11 = false → R.eq 16 11 = false → False := hr4_of hnorain 3 4 6 1 5 rfl
  have hr4039 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4005 : R.eq 7 11 = false → R.eq 7 13 = false → R.eq 7 3 = false → R.eq 11 13 = false → R.eq 11 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 1 5 3 0 rfl
  have hr4087 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr3995 : R.eq 11 14 = false → R.eq 11 6 = false → R.eq 11 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 1 5 4 0 2 rfl
  have c4184 : R.eq 1 14 = false → R.eq 5 6 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4032; let u2 := hm4168; hr4010 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4195 : R.eq 0 9 = false → R.eq 0 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4096; let u2 := hm4153; hr4043 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4213 : R.eq 4 19 = false → R.eq 11 18 = false → R.eq 11 19 = false → False := fun _ a1 a2 => let u0 := hm3996; let u1 := hm4006; let u2 := hm4020; let u3 := hm4032; let u4 := hm4037; let u5 := hm4040; let u6 := hm4066; let u7 := hm4067; let u8 := hm4096; let u9 := hm4102; let u10 := hm4103; let u11 := hm4130; let u12 := hm4132; let u13 := hm4133; let u14 := hm4137; let u15 := hm4149; let u16 := hm4151; let u17 := hm4153; let u18 := hm4156; let u19 := hm4159; let u20 := r4_4 hr4099 u11 a2 a1 u12 (R.symmF u15); let u21 := R.transF1 (R.symm 14 18 u20) u7; let u22 := R.transF1 u20 u4; let u23 := R.transF1 (R.symm 14 18 u20) u16; let u24 := r4_4 hr4116 (R.symmF u17) (R.symmF u23) (R.symmF a1) (R.symmF u8) u18; let u25 := R.transF1 (R.symm 9 11 u24) u19; let u26 := R.transF1 u24 u0; let u27 := r4_2 hr4170 u9 u22 u11 (R.symmF u25) (R.symmF u1); let u28 := R.symm 18 2 (r4_2 hr4165 (R.symmF u17) (R.symmF u21) (R.symmF u2) (R.symmF u26) (R.symmF u5)); let u29 := R.transF1 u27 u3; let u30 := R.transF1 (R.symm 2 18 u28) u6; let u31 := R.transF1 (R.symm 2 18 u28) u13; hr4018 (R.symmF u4) (R.symmF u30) (R.symmF u31) (R.symmF u14) (R.symmF u29) u10
  have c4225 : R.eq 2 13 = false → R.eq 11 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4023; let u2 := hm4147; hr4085 (R.symmF u1) (R.symmF a1) (R.symmF a2) u0 a0 u2
  have c4245 : R.eq 7 18 = false → R.eq 9 11 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm4096; let u1 := hm4153; let u2 := hm4156; hr4116 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4253 : R.eq 0 13 = false → R.eq 1 4 = false → R.eq 1 13 = false → False := fun a0 a1 a2 => let u0 := hm4103; let u1 := hm4119; let u2 := hm4137; hr4125 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4257 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4037; let u1 := hm4132; let u2 := hm4149; hr4129 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4258 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4078; let u1 := hm4134; let u2 := hm4147; hr4131 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4265 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4113; let u1 := hm4119; let u2 := hm4169; hr4143 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4279 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4040; let u2 := hm4153; hr4165 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4280 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4054; let u2 := hm4134; hr4166 u2 a2 a0 (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4282 : R.eq 4 6 = false → R.eq 6 11 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4102; let u2 := hm4130; hr4170 u1 a2 a0 u2 (R.symmF a1) (R.symmF u0)
  have c4293 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4006; let u2 := hm4008; let u3 := hm4025; let u4 := hm4032; let u5 := hm4037; let u6 := hm4052; let u7 := hm4097; let u8 := hm4102; let u9 := hm4103; let u10 := hm4109; let u11 := hm4119; let u12 := hm4130; let u13 := hm4132; let u14 := hm4133; let u15 := hm4137; let u16 := hm4141; let u17 := hm4147; let u18 := hm4149; let u19 := hm4151; let u20 := hm4156; let u21 := hm4168; let u22 := hm4169; let u23 := hm4172; let u24 := R.transF1 (R.symm 13 19 a0) u16; let u25 := R.transF1 (R.symm 13 19 a0) u11; let u26 := R.transF1 (R.symm 13 19 a0) u17; let u27 := R.transF1 a1 u0; let u28 := R.transF1 (R.symm 18 20 a1) u5; let u29 := R.symm 14 3 (r4_2 hr4039 u13 u27 (R.symmF u18) (R.symmF u24) (R.symmF u6)); let u30 := of_f (fun u_h => c4257 u_h u25 u27); let u31 := of_f (fun u_h => c4213 u25 u_h u26); let u32 := R.transF2 (R.symm 3 14 u29) (R.symmF u19); let u33 := R.transF2 (R.symm 3 14 u29) (R.symmF u12); let u34 := r4_1 hr4005 u20 (R.symmF u32) u17 (R.symmF u33) (R.symmF u16); let u35 := R.transF1 (R.symm 7 13 u34) u2; let u36 := R.symm 20 0 (r4_2 hr4087 (R.symmF u22) (R.symmF u28) (R.symmF u11) (R.symmF u35) (R.symmF u15)); let u37 := R.transF2 (R.symm 13 19 a0) (R.symmF u7); let u38 := R.transF1 (R.symm 3 14 u29) u23; let u39 := R.transF1 (R.symm 3 14 u29) (R.symmF u10); let u40 := R.transF1 u30 u38; let u41 := R.trans 11 18 20 u31 a1; let u42 := of_f (fun u_h => c4253 u35 u40 u_h); let u43 := R.transF1 (R.symm 0 20 u36) (R.symmF u9); let u44 := of_f (fun u_h => c4184 u38 u_h u39); let u45 := R.transF1 u41 u43; let u46 := R.transF1 (R.symm 1 13 u42) (R.symmF u14); let u47 := R.transF2 u44 u3; let u48 := R.symm 11 6 (r4_1 hr3995 u12 (R.symmF u45) (R.symmF u1) (R.symmF u38) (R.symmF u4)); let u49 := of_f (fun u_h => c4225 u46 u_h u37); R.transC u48 u49 u47
  have c4294 : R.eq 18 20 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4037; let u2 := hm4102; let u3 := hm4130; let u4 := hm4132; let u5 := hm4134; let u6 := hm4147; let u7 := hm4149; let u8 := hm4153; let u9 := hm4169; let u10 := of_t (fun u_h => c4293 u_h a0); let u11 := R.transF1 a0 u0; let u12 := R.transF1 (R.symm 18 20 a0) u1; let u13 := of_f (fun u_h => c4265 u_h u12 u10); let u14 := R.transF1 (R.symm 4 19 u13) (R.symmF u2); let u15 := r4_2 hr4099 u3 u14 u4 u11 (R.symmF u7); let u16 := of_f (fun u_h => c4258 u_h u14 u10); R.transC u16 u15 u8
  have c4296 : R.eq 9 11 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4130; let u1 := hm4132; let u2 := hm4134; let u3 := hm4149; let u4 := hm4153; let u5 := R.transF2 a0 u2; let u6 := R.transF2 a0 u4; hr4099 u0 u5 u6 u1 a1 (R.symmF u3)
  have c4297 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4102; let u2 := hm4132; let u3 := hm4134; let u4 := hm4147; let u5 := hm4149; let u6 := hm4169; let u7 := of_t (fun u_h => c4296 u_h a1); let u8 := of_f (fun u_h => c4258 u7 u_h a0); let u9 := R.transF1 (R.symm 11 19 u8) u1; let u10 := of_f (fun u_h => c4257 u_h u9 a1); let u11 := R.transF2 (R.symm 4 14 u10) u0; c4265 u9 u11 a0
  have c4298 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4000; let u1 := hm4008; let u2 := hm4052; let u3 := hm4096; let u4 := hm4102; let u5 := hm4119; let u6 := hm4130; let u7 := hm4132; let u8 := hm4137; let u9 := hm4141; let u10 := hm4147; let u11 := hm4149; let u12 := hm4151; let u13 := hm4153; let u14 := hm4156; let u15 := hm4169; let u16 := hm4182; let u17 := of_t (fun u_h => c4294 u_h); let u18 := of_t (fun u_h => c4296 u_h a0); let u19 := of_f (fun u_h => c4297 u_h a0); let u20 := R.transF1 (R.symm 13 19 u19) u9; let u21 := R.transF1 (R.symm 13 19 u19) u5; let u22 := R.transF1 (R.symm 13 19 u19) u10; let u23 := R.symm 14 3 (r4_2 hr4039 u7 a0 (R.symmF u11) (R.symmF u20) (R.symmF u2)); let u24 := of_f (fun u_h => c4257 u_h u21 a0); let u25 := of_f (fun u_h => c4280 u18 u22 u_h); let u26 := of_f (fun u_h => c4213 u21 u_h u22); let u27 := R.transF2 (R.symm 3 14 u23) (R.symmF u12); let u28 := R.transF2 (R.symm 3 14 u23) (R.symmF u6); let u29 := R.transF2 (R.symm 4 14 u24) u0; let u30 := R.transF1 u25 u16; let u31 := R.transF1 (R.symm 11 18 u26) u14; let u32 := r4_1 hr4005 u14 (R.symmF u27) u10 (R.symmF u28) (R.symmF u9); let u33 := of_f (fun u_h => c4195 u30 u_h u31); let u34 := R.transF1 (R.symm 7 13 u32) u1; let u35 := R.transF2 (R.symm 0 18 u33) u17; hr4087 (R.symmF u15) (R.symmF u29) (R.symmF u35) (R.symmF u5) (R.symmF u34) (R.symmF u8)
  exact let u0 := hm3996; let u1 := hm4032; let u2 := hm4037; let u3 := hm4066; let u4 := hm4067; let u5 := hm4103; let u6 := hm4130; let u7 := hm4133; let u8 := hm4137; let u9 := hm4151; let u10 := hm4153; let u11 := hm4156; let u12 := hm4159; let u13 := of_f (fun u_h => c4298 u_h); let u14 := R.transF1 (R.symm 14 18 u13) u4; let u15 := R.transF1 (R.symm 14 18 u13) u6; let u16 := R.transF1 u13 u2; let u17 := R.transF1 (R.symm 14 18 u13) u9; let u18 := of_f (fun u_h => c4245 u17 u_h u15); let u19 := R.transF1 (R.symm 9 11 u18) u12; let u20 := R.transF1 u18 u0; let u21 := of_f (fun u_h => c4282 u_h u19 u16); let u22 := of_f (fun u_h => c4279 u20 u_h u14); let u23 := R.transF1 u21 u1; let u24 := R.transF1 (R.symm 2 18 u22) u3; let u25 := R.transF1 (R.symm 2 18 u22) u7; hr4018 (R.symmF u2) (R.symmF u24) (R.symmF u25) (R.symmF u8) (R.symmF u23) u5

theorem bad24_78 : ¬ PathGood 2 4 (codeToTourney 7 526944) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 526944 c
  have hm4000 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm4072 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4142 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4041 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4091 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4112 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4104 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4173 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4176 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4037 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4088 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4147 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4168 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4028 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4157 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4188 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4124 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4132 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4152 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4012 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4105 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4144 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4003 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4171 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4052 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4131 : R.eq 6 19 = false := hm2_of hnomono 0 4 6 rfl
  have hm4150 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4170 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4193 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4021 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4026 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4030 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4034 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4055 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4095 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4110 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4205 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hr4033 : R.eq 16 11 = false → R.eq 16 14 = false → R.eq 16 8 = false → R.eq 11 14 = false → R.eq 11 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 6 1 5 4 2 rfl
  have hr4045 : R.eq 8 5 = false → R.eq 8 4 = false → R.eq 8 11 = false → R.eq 5 4 = false → R.eq 5 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 4 2 3 1 5 rfl
  have hr4128 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 11 = false → R.eq 9 7 = false → R.eq 9 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 6 3 4 1 5 rfl
  have hr4138 : R.eq 18 4 = false → R.eq 18 11 = false → R.eq 18 14 = false → R.eq 4 11 = false → R.eq 4 14 = false → R.eq 11 14 = false → False := hr4_of hnorain 6 3 1 5 4 rfl
  have hr4143 : R.eq 11 13 = false → R.eq 11 9 = false → R.eq 11 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 1 5 3 4 6 rfl
  have hr4149 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 6 = false → R.eq 13 3 = false → R.eq 13 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 6 5 3 0 4 rfl
  have hr4162 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4189 : R.eq 3 6 = false → R.eq 3 7 = false → R.eq 3 11 = false → R.eq 6 7 = false → R.eq 6 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 3 0 4 1 5 rfl
  have hr4192 : R.eq 14 19 = false → R.eq 14 17 = false → R.eq 14 1 = false → R.eq 19 17 = false → R.eq 19 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 5 4 6 2 0 rfl
  have hr4204 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 5 4 1 0 rfl
  have hr4039 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4087 : R.eq 4 11 = false → R.eq 4 14 = false → R.eq 4 19 = false → R.eq 11 14 = false → R.eq 11 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 1 5 4 6 rfl
  have hr4108 : R.eq 11 14 = false → R.eq 11 19 = false → R.eq 11 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 1 5 4 6 3 rfl
  have hr4023 : R.eq 5 4 = false → R.eq 5 11 = false → R.eq 5 14 = false → R.eq 4 11 = false → R.eq 4 14 = false → R.eq 11 14 = false → False := hr4_of hnorain 2 3 1 5 4 rfl
  have hr4056 : R.eq 16 0 = false → R.eq 16 6 = false → R.eq 16 8 = false → R.eq 0 6 = false → R.eq 0 8 = false → R.eq 6 8 = false → False := hr4_of hnorain 6 1 0 4 2 rfl
  have c4212 : R.eq 8 11 = false → R.eq 8 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4072; let u2 := hm4142; hr4033 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u1)
  have c4217 : R.eq 4 8 = false → R.eq 5 11 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4041; let u1 := hm4091; let u2 := hm4112; hr4045 (R.symmF u0) (R.symmF a0) a2 (R.symmF u1) a1 u2
  have c4275 : R.eq 7 18 = false → R.eq 9 11 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm4104; let u1 := hm4173; let u2 := hm4176; hr4128 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4283 : R.eq 4 14 = false → R.eq 11 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4037; let u1 := hm4112; let u2 := hm4142; hr4138 (R.symmF u0) (R.symmF a1) (R.symmF a2) u1 a0 u2
  have c4287 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4147; let u2 := hm4168; hr4143 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4291 : R.eq 3 20 = false → R.eq 6 13 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4157; let u2 := hm4188; hr4149 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4301 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4124; let u1 := hm4132; let u2 := hm4188; hr4162 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4320 : R.eq 3 7 = false → R.eq 3 11 = false → R.eq 6 11 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4152; let u2 := hm4176; hr4189 u0 a0 a1 u1 a2 u2
  have c4323 : R.eq 1 14 = false → R.eq 1 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4105; let u2 := hm4144; hr4192 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4334 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4003; let u2 := hm4171; hr4204 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4336 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4052; let u2 := hm4112; let u3 := hm4131; let u4 := hm4132; let u5 := hm4142; let u6 := hm4144; let u7 := hm4150; let u8 := hm4152; let u9 := hm4157; let u10 := hm4168; let u11 := hm4170; let u12 := hm4188; let u13 := hm4193; let u14 := R.transF1 (R.symm 13 19 a0) u9; let u15 := R.transF1 a0 u3; let u16 := R.transF1 (R.symm 13 19 a0) u10; let u17 := R.transF1 a1 u0; let u18 := R.symm 14 3 (r4_2 hr4039 u6 u17 (R.symmF u11) (R.symmF u14) (R.symmF u1)); let u19 := R.transF2 (R.symm 3 14 u18) u0; let u20 := of_f (fun u_h => c4291 u19 u15 u_h); let u21 := R.transF1 (R.symm 13 19 a0) u4; let u22 := r4_1 hr4087 u2 u21 u5 u16 u6; let u23 := R.transF1 (R.symm 6 20 u20) u13; let u24 := R.transF1 (R.symm 6 20 u20) (R.symmF u8); let u25 := R.transF1 (R.symm 4 14 u22) u7; c4334 u25 u23 u24
  have c4337 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4037; let u2 := hm4112; let u3 := hm4142; let u4 := hm4144; let u5 := hm4147; let u6 := hm4168; let u7 := hm4170; let u8 := hm4173; let u9 := hm4188; let u10 := of_t (fun u_h => c4336 u_h a0); let u11 := R.transF1 a0 u0; let u12 := R.transF1 (R.symm 18 20 a0) u1; let u13 := of_f (fun u_h => c4301 u_h u12 u10); let u14 := R.transF1 (R.symm 4 19 u13) (R.symmF u2); let u15 := r4_2 hr4108 u3 u14 u4 u11 (R.symmF u7); let u16 := of_f (fun u_h => c4287 u_h u14 u10); R.transC u16 u15 u8
  have c4338 : R.eq 11 19 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4142; let u1 := hm4144; let u2 := hm4147; let u3 := hm4168; let u4 := hm4170; let u5 := hm4173; let u6 := r4_2 hr4108 u0 a0 u1 a2 (R.symmF u4); let u7 := of_f (fun u_h => c4287 u_h a0 a1); R.transC u7 u6 u5
  have c4339 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4112; let u2 := hm4142; let u3 := hm4170; let u4 := hm4188; let u5 := of_f (fun u_h => c4338 u_h a0 a1); let u6 := R.transF2 (R.symm 11 19 u5) (R.symmF u3); let u7 := R.transF1 (R.symm 11 19 u5) u1; let u8 := of_f (fun u_h => c4283 u_h u6 a1); let u9 := of_f (fun u_h => c4301 u7 u_h a0); R.transC (R.symm 4 14 u8) u9 u0
  have c4340 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3998; let u1 := hm4052; let u2 := hm4131; let u3 := hm4142; let u4 := hm4144; let u5 := hm4157; let u6 := hm4168; let u7 := hm4170; let u8 := hm4171; let u9 := hm4188; let u10 := of_t (fun u_h => c4337 u_h); let u11 := of_f (fun u_h => c4339 u_h a0); let u12 := R.transF1 (R.symm 13 19 u11) u5; let u13 := R.transF1 u11 u2; let u14 := R.transF1 (R.symm 13 19 u11) u6; let u15 := R.symm 14 3 (r4_2 hr4039 u4 a0 (R.symmF u7) (R.symmF u12) (R.symmF u1)); let u16 := r4_2 hr4108 u3 u14 u4 a0 (R.symmF u7); let u17 := R.transF2 (R.symm 3 14 u15) u0; let u18 := R.transF2 (R.symm 3 14 u15) (R.symmF u8); let u19 := R.transF2 (R.symm 3 14 u15) (R.symmF u3); let u20 := R.transF2 (R.symm 11 18 u16) u10; let u21 := of_f (fun u_h => c4291 u17 u13 u_h); let u22 := of_f (fun u_h => c4320 u18 u19 u_h); R.transC (R.symm 6 11 u22) u21 u20
  exact let u0 := hm4021; let u1 := hm4026; let u2 := hm4030; let u3 := hm4034; let u4 := hm4037; let u5 := hm4055; let u6 := hm4072; let u7 := hm4091; let u8 := hm4095; let u9 := hm4110; let u10 := hm4112; let u11 := hm4142; let u12 := hm4144; let u13 := hm4147; let u14 := hm4150; let u15 := hm4171; let u16 := hm4173; let u17 := hm4176; let u18 := hm4193; let u19 := hm4205; let u20 := of_f (fun u_h => c4340 u_h); let u21 := R.transF1 (R.symm 14 18 u20) u11; let u22 := R.transF1 (R.symm 14 18 u20) u15; let u23 := R.transF1 u20 u4; let u24 := of_f (fun u_h => c4275 u22 u_h u21); let u25 := R.transF2 u24 u13; let u26 := R.transF1 (R.symm 9 11 u24) u8; let u27 := R.transF1 (R.symm 9 11 u24) u0; let u28 := r4_2 hr4087 u10 u23 u11 u25 u12; let u29 := of_f (fun u_h => c4217 u_h u26 u27); let u30 := r4_2 hr4023 (R.symmF u7) u26 u10 u23 u11; let u31 := R.transF2 (R.symm 4 19 u28) (R.symmF u5); let u32 := R.transF1 (R.symm 4 8 u29) u14; let u33 := R.transF1 u29 u2; let u34 := R.transF2 u29 u31; let u35 := R.transF2 u30 u1; let u36 := R.symm 16 6 (r4_1 hr4056 (R.symmF u19) (R.symmF u34) u18 u32 u9); let u37 := R.transF1 (R.symm 4 19 u28) u33; let u38 := of_f (fun u_h => c4212 u27 u34 u_h); let u39 := R.transF1 (R.symm 6 16 u36) u3; let u40 := of_f (fun u_h => c4323 u_h u37 u35); R.transC u40 u38 u39

theorem bad24_79 : ¬ PathGood 2 4 (codeToTourney 7 559648) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 559648 c
  have hm4000 : R.eq 15 17 = false := hm2_of hnomono 0 6 2 rfl
  have hm4031 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4111 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4203 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4010 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4023 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4029 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4037 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4088 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4162 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4048 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4131 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4164 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4194 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4116 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm4215 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4054 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4197 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4083 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4145 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4193 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4003 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4106 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4124 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4169 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4006 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm4017 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4035 : R.eq 15 16 = false := hm2_of hnomono 0 6 1 rfl
  have hm4139 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4209 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4153 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4032 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4108 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4018 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm3996 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4052 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4070 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4072 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4180 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4192 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4053 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hr4041 : R.eq 6 15 = false → R.eq 6 17 = false → R.eq 6 2 = false → R.eq 15 17 = false → R.eq 15 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 4 0 6 2 1 rfl
  have hr4050 : R.eq 9 6 = false → R.eq 9 15 = false → R.eq 9 17 = false → R.eq 6 15 = false → R.eq 6 17 = false → R.eq 15 17 = false → False := hr4_of hnorain 3 4 0 6 2 rfl
  have hr4058 : R.eq 14 6 = false → R.eq 14 15 = false → R.eq 14 17 = false → R.eq 6 15 = false → R.eq 6 17 = false → R.eq 15 17 = false → False := hr4_of hnorain 5 4 0 6 2 rfl
  have hr4063 : R.eq 9 8 = false → R.eq 9 1 = false → R.eq 9 15 = false → R.eq 8 1 = false → R.eq 8 15 = false → R.eq 1 15 = false → False := hr4_of hnorain 3 4 2 0 6 rfl
  have hr4077 : R.eq 11 14 = false → R.eq 11 8 = false → R.eq 11 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 1 5 4 2 0 rfl
  have hr4105 : R.eq 4 11 = false → R.eq 4 14 = false → R.eq 4 19 = false → R.eq 11 14 = false → R.eq 11 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 1 5 4 6 rfl
  have hr4127 : R.eq 11 14 = false → R.eq 11 19 = false → R.eq 11 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 1 5 4 6 3 rfl
  have hr4092 : R.eq 1 15 = false → R.eq 1 20 = false → R.eq 1 13 = false → R.eq 15 20 = false → R.eq 15 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 2 0 6 5 3 rfl
  have hr4093 : R.eq 1 15 = false → R.eq 1 18 = false → R.eq 1 9 = false → R.eq 15 18 = false → R.eq 15 9 = false → R.eq 18 9 = false → False := hr4_of hnorain 2 0 6 3 4 rfl
  have hr4097 : R.eq 19 20 = false → R.eq 19 12 = false → R.eq 19 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 4 6 5 2 0 rfl
  have hr4099 : R.eq 1 15 = false → R.eq 1 20 = false → R.eq 1 14 = false → R.eq 15 20 = false → R.eq 15 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 2 0 6 5 4 rfl
  have hr4138 : R.eq 13 9 = false → R.eq 13 19 = false → R.eq 13 17 = false → R.eq 9 19 = false → R.eq 9 17 = false → R.eq 19 17 = false → False := hr4_of hnorain 5 3 4 6 2 rfl
  have hr4142 : R.eq 3 15 = false → R.eq 3 16 = false → R.eq 3 11 = false → R.eq 15 16 = false → R.eq 15 11 = false → R.eq 16 11 = false → False := hr4_of hnorain 3 0 6 1 5 rfl
  have hr4156 : R.eq 18 4 = false → R.eq 18 11 = false → R.eq 18 14 = false → R.eq 4 11 = false → R.eq 4 14 = false → R.eq 11 14 = false → False := hr4_of hnorain 6 3 1 5 4 rfl
  have hr4171 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 3 = false → R.eq 12 5 = false → R.eq 12 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 5 2 3 0 rfl
  have hr4172 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 6 = false → R.eq 13 9 = false → R.eq 13 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 6 5 3 4 0 rfl
  have hr4182 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 6 5 3 1 rfl
  have hr4199 : R.eq 17 5 = false → R.eq 17 4 = false → R.eq 17 11 = false → R.eq 5 4 = false → R.eq 5 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 6 2 3 1 5 rfl
  have hr4051 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr3994 : R.eq 11 13 = false → R.eq 11 3 = false → R.eq 11 15 = false → R.eq 13 3 = false → R.eq 13 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 1 5 3 0 6 rfl
  have hr4007 : R.eq 11 14 = false → R.eq 11 6 = false → R.eq 11 15 = false → R.eq 14 6 = false → R.eq 14 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 1 5 4 0 6 rfl
  have hr3997 : R.eq 16 11 = false → R.eq 16 13 = false → R.eq 16 9 = false → R.eq 11 13 = false → R.eq 11 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 6 1 5 3 4 rfl
  have hr4015 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 6 5 3 0 rfl
  have c4240 : R.eq 2 6 = false → R.eq 6 17 = false → R.eq 2 15 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4031; let u2 := hm4111; hr4041 u2 a1 (R.symmF a0) u0 (R.symmF a2) (R.symmF u1)
  have c4245 : R.eq 6 17 = false → R.eq 9 15 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4111; let u2 := hm4203; hr4050 (R.symmF u2) a1 a2 u1 a0 u0
  have c4247 : R.eq 6 17 = false → R.eq 14 15 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4010; let u2 := hm4111; hr4058 (R.symmF u1) a1 a2 u2 a0 u0
  have c4252 : R.eq 1 9 = false → R.eq 8 15 = false → R.eq 9 15 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4029; let u2 := hm4037; hr4063 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4263 : R.eq 1 11 = false → R.eq 1 14 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4037; let u1 := hm4088; let u2 := hm4162; hr4077 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4270 : R.eq 4 19 = false → R.eq 11 18 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4048; let u1 := hm4131; let u2 := hm4162; let u3 := hm4164; let u4 := hm4194; let u5 := r4_1 hr4105 u1 a0 u2 a2 u3; let u6 := R.transF2 u5 u0; hr4127 u2 a2 a1 u3 u6 (R.symmF u4)
  have c4274 : R.eq 1 13 = false → R.eq 1 20 = false → R.eq 13 15 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4116; let u2 := hm4215; hr4092 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c4275 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 9 15 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4054; let u2 := hm4197; hr4093 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c4279 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4083; let u1 := hm4145; let u2 := hm4193; hr4097 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4280 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4023; let u2 := hm4116; hr4099 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4304 : R.eq 9 17 = false → R.eq 13 17 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4106; let u1 := hm4124; let u2 := hm4169; hr4138 (R.symmF u0) a2 a1 u2 a0 (R.symmF u1)
  have c4307 : R.eq 3 11 = false → R.eq 3 16 = false → R.eq 11 15 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4017; let u2 := hm4035; hr4142 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4319 : R.eq 4 14 = false → R.eq 11 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4048; let u1 := hm4131; let u2 := hm4162; hr4156 (R.symmF u0) (R.symmF a1) (R.symmF a2) u1 a0 u2
  have c4331 : R.eq 3 12 = false → R.eq 3 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4083; let u1 := hm4139; let u2 := hm4209; hr4171 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4332 : R.eq 6 13 = false → R.eq 6 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4106; let u1 := hm4203; let u2 := hm4215; hr4172 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4340 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4145; let u1 := hm4153; let u2 := hm4215; hr4182 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4352 : R.eq 4 17 = false → R.eq 5 11 = false → R.eq 11 17 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4108; let u2 := hm4131; hr4199 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c4378 : R.eq 17 20 = true → R.eq 1 19 = false → R.eq 3 19 = false → R.eq 3 20 = false → False := fun a0 a1 a2 a3 => let u0 := hm4018; let u1 := hm4032; let u2 := hm4145; let u3 := hm4193; let u4 := hm4209; let u5 := R.transF1 (R.symm 17 20 a0) u0; let u6 := R.transF1 (R.symm 17 20 a0) u1; let u7 := of_f (fun u_h => c4279 a1 u5 u_h); let u8 := of_f (fun u_h => c4331 u_h a3 u6); R.transC u8 u7 a2
  have c4379 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3996; let u1 := hm4003; let u2 := hm4006; let u3 := hm4010; let u4 := hm4017; let u5 := hm4018; let u6 := hm4023; let u7 := hm4052; let u8 := hm4054; let u9 := hm4070; let u10 := hm4072; let u11 := hm4106; let u12 := hm4111; let u13 := hm4131; let u14 := hm4153; let u15 := hm4162; let u16 := hm4164; let u17 := hm4180; let u18 := hm4192; let u19 := hm4194; let u20 := hm4197; let u21 := hm4203; let u22 := hm4215; let u23 := R.transF1 (R.symm 13 19 a0) u17; let u24 := R.transF1 (R.symm 13 19 a0) u14; let u25 := R.transF2 (R.symm 13 19 a0) (R.symmF u10); let u26 := R.transF1 (R.symm 13 19 a0) u18; let u27 := R.transF1 (R.symm 18 20 a1) u9; let u28 := R.transF1 a1 u1; let u29 := R.symm 14 3 (r4_2 hr4051 u16 u28 (R.symmF u19) (R.symmF u23) (R.symmF u9)); let u30 := of_f (fun u_h => c4270 u24 u_h u26); let u31 := R.transF2 u29 u4; let u32 := R.transF1 u30 u9; let u33 := R.transF2 (R.symm 11 18 u30) (R.symmF u8); let u34 := R.transF1 u30 u20; let u35 := r4_4 hr3994 u18 (R.symmF u32) u33 (R.symmF u17) u4; let u36 := R.symm 11 6 (r4_1 hr4007 u15 u33 (R.symmF u3) u31 u12); let u37 := of_f (fun u_h => c4307 u32 u_h u33); let u38 := R.symm 16 9 (r4_2 hr3997 (R.symmF u2) (R.symmF u25) u18 (R.symmF u34) (R.symmF u11)); let u39 := R.transF1 u35 u12; let u40 := R.transF2 u37 u27; let u41 := R.transF2 (R.symm 9 16 u38) u40; let u42 := of_f (fun u_h => c4332 u39 u_h u41); let u43 := R.transF1 u35 u6; let u44 := R.transF1 (R.symm 13 15 u35) u11; let u45 := R.transF1 u36 u0; let u46 := R.transF1 (R.symm 13 19 a0) u43; let u47 := of_t (fun u_h => c4378 u_h u46 u23 u27); let u48 := R.transF2 (R.symm 6 20 u42) (R.symmF u47); let u49 := of_f (fun u_h => c4245 u48 u44 u_h); let u50 := R.transF1 u49 u5; let u51 := of_f (fun u_h => c4252 u50 u_h u44); let u52 := of_f (fun u_h => c4240 u45 u48 u_h); R.transC u52 (R.symm 8 15 u51) u7
  have c4380 : R.eq 18 20 = true → False := fun a0 => let u0 := hm4003; let u1 := hm4048; let u2 := hm4054; let u3 := hm4070; let u4 := hm4072; let u5 := hm4131; let u6 := hm4145; let u7 := hm4162; let u8 := hm4164; let u9 := hm4180; let u10 := hm4215; let u11 := of_t (fun u_h => c4379 u_h a0); let u12 := R.transF1 (R.symm 18 20 a0) u3; let u13 := R.transF1 a0 u0; let u14 := R.transF1 (R.symm 18 20 a0) u1; let u15 := R.symm 19 3 (r4_2 hr4015 u6 (R.symmF u11) (R.symmF u10) (R.symmF u12) (R.symmF u9)); let u16 := of_f (fun u_h => c4340 u_h u14 u11); let u17 := R.transF2 (R.symm 3 19 u15) (R.symmF u4); let u18 := R.trans 3 19 4 u15 (R.symm 4 19 u16); let u19 := R.transF2 (R.symm 4 19 u16) (R.symmF u8); let u20 := R.transF2 (R.symm 3 4 u18) u5; let u21 := of_f (fun u_h => c4307 u20 u17 u_h); let u22 := R.transF2 (R.symm 11 15 u21) u2; c4319 u19 u22 u13
  have c4382 : R.eq 13 17 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4003; let u2 := hm4017; let u3 := hm4018; let u4 := hm4023; let u5 := hm4053; let u6 := hm4088; let u7 := hm4116; let u8 := hm4139; let u9 := hm4153; let u10 := hm4162; let u11 := hm4180; let u12 := hm4192; let u13 := hm4215; let u14 := R.transF1 a0 u3; let u15 := R.transF2 (R.symm 13 17 a0) (R.symmF u0); let u16 := R.transF1 (R.symm 13 17 a0) u9; let u17 := R.transF1 (R.symm 13 17 a0) u12; let u18 := of_f (fun u_h => c4274 u14 u_h u15); let u19 := of_f (fun u_h => c4352 u16 u_h u17); let u20 := R.transF2 (R.symm 1 20 u18) (R.symmF u1); let u21 := R.transF1 (R.symm 5 11 u19) u8; let u22 := r4_2 hr3994 u12 (R.symmF u21) (R.symmF u11) u15 u2; let u23 := R.transF1 (R.symm 5 11 u19) (R.symmF u5); let u24 := of_f (fun u_h => c4263 u_h u20 u23); R.transC u24 u22 u4
  have c4383 : R.eq 9 17 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4018; let u2 := hm4088; let u3 := hm4111; let u4 := hm4116; let u5 := hm4197; let u6 := hm4203; let u7 := of_t (fun u_h => c4380 u_h); let u8 := R.transF1 a0 u1; let u9 := R.transF1 (R.symm 9 17 a0) u6; let u10 := R.transF2 (R.symm 9 17 a0) (R.symmF u0); let u11 := of_f (fun u_h => c4252 u8 u_h u10); let u12 := of_f (fun u_h => c4275 u8 u_h u10); let u13 := R.transF1 (R.symm 8 15 u11) (R.symmF u2); let u14 := R.transF2 (R.symm 1 18 u12) u7; let u15 := of_f (fun u_h => c4247 u9 u13 u_h); let u16 := of_f (fun u_h => c4280 u_h u14 u13); R.transC u16 u15 u1
  exact let u0 := hm4003; let u1 := hm4006; let u2 := hm4010; let u3 := hm4017; let u4 := hm4048; let u5 := hm4054; let u6 := hm4070; let u7 := hm4072; let u8 := hm4106; let u9 := hm4111; let u10 := hm4131; let u11 := hm4153; let u12 := hm4162; let u13 := hm4164; let u14 := hm4169; let u15 := hm4180; let u16 := hm4192; let u17 := hm4194; let u18 := hm4197; let u19 := hm4203; let u20 := hm4215; let u21 := of_t (fun u_h => c4380 u_h); let u22 := of_t (fun u_h => c4382 u_h); let u23 := of_t (fun u_h => c4383 u_h); let u24 := of_f (fun u_h => c4304 u23 u22 u_h); let u25 := R.transF1 (R.symm 13 19 u24) u15; let u26 := R.transF1 (R.symm 13 19 u24) u11; let u27 := R.transF2 (R.symm 13 19 u24) (R.symmF u7); let u28 := R.transF1 (R.symm 13 19 u24) u16; let u29 := r4_1 hr4105 u10 u26 u12 u28 u13; let u30 := of_f (fun u_h => c4270 u26 u_h u28); let u31 := R.transF2 u29 u4; let u32 := R.transF2 (R.symm 11 18 u30) u21; let u33 := R.transF1 u30 u6; let u34 := R.transF2 (R.symm 11 18 u30) (R.symmF u5); let u35 := R.transF1 u30 u18; let u36 := R.symm 14 3 (r4_2 hr4051 u13 u31 (R.symmF u17) (R.symmF u25) (R.symmF u6)); let u37 := of_f (fun u_h => c4307 u33 u_h u34); let u38 := r4_4 hr3994 u16 (R.symmF u33) u34 (R.symmF u15) u3; let u39 := R.symm 16 9 (r4_2 hr3997 (R.symmF u1) (R.symmF u27) u16 (R.symmF u35) (R.symmF u8)); let u40 := R.transF2 (R.symm 3 14 u36) u0; let u41 := R.transF2 u36 u3; let u42 := R.transF2 u37 u40; let u43 := R.transF1 u38 u9; let u44 := R.transF2 (R.symm 9 16 u39) u42; let u45 := R.symm 11 6 (r4_1 hr4007 u12 u34 (R.symmF u2) u41 u9); let u46 := of_f (fun u_h => c4332 u43 u_h u44); R.transC (R.symm 6 11 u45) u46 u32

theorem bad24_80 : ¬ PathGood 2 4 (codeToTourney 7 525074) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 525074 c
  have hm3998 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4033 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4059 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4031 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4055 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4067 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4085 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4043 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4099 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4114 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm3991 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4024 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm4146 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4119 : R.eq 8 19 = false := hm2_of hnomono 2 4 6 rfl
  have hm4125 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4048 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4086 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4105 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm3993 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4000 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4025 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4064 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4077 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4142 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4134 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4005 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4057 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4107 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4030 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4128 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4006 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4089 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4046 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4083 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4112 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4121 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4130 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4113 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4002 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hr4013 : R.eq 18 5 = false → R.eq 18 8 = false → R.eq 18 7 = false → R.eq 5 8 = false → R.eq 5 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 6 3 2 4 1 rfl
  have hr4038 : R.eq 20 12 = false → R.eq 20 8 = false → R.eq 20 7 = false → R.eq 12 8 = false → R.eq 12 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 6 5 2 4 1 rfl
  have hr4039 : R.eq 11 4 = false → R.eq 11 5 = false → R.eq 11 8 = false → R.eq 4 5 = false → R.eq 4 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 5 1 3 2 4 rfl
  have hr4052 : R.eq 4 9 = false → R.eq 4 19 = false → R.eq 4 20 = false → R.eq 9 19 = false → R.eq 9 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 1 3 4 6 5 rfl
  have hr4062 : R.eq 4 3 = false → R.eq 4 1 = false → R.eq 4 8 = false → R.eq 3 1 = false → R.eq 3 8 = false → R.eq 1 8 = false → False := hr4_of hnorain 1 3 0 2 4 rfl
  have hr4066 : R.eq 1 8 = false → R.eq 1 19 = false → R.eq 1 18 = false → R.eq 8 19 = false → R.eq 8 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 0 2 4 6 3 rfl
  have hr4071 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 5 1 0 2 rfl
  have hr4080 : R.eq 1 8 = false → R.eq 1 19 = false → R.eq 1 20 = false → R.eq 8 19 = false → R.eq 8 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 0 2 4 6 5 rfl
  have hr4108 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 5 4 0 2 rfl
  have hr4120 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 7 = false → R.eq 13 9 = false → R.eq 13 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 6 5 3 4 1 rfl
  have hr4124 : R.eq 13 9 = false → R.eq 13 6 = false → R.eq 13 1 = false → R.eq 9 6 = false → R.eq 9 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 5 3 4 0 2 rfl
  have hr3996 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4148 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr4136 : R.eq 18 5 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 3 2 1 0 rfl
  have hr4139 : R.eq 14 7 = false → R.eq 14 4 = false → R.eq 14 3 = false → R.eq 7 4 = false → R.eq 7 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 5 4 1 3 0 rfl
  have hr4140 : R.eq 4 5 = false → R.eq 4 8 = false → R.eq 4 19 = false → R.eq 5 8 = false → R.eq 5 19 = false → R.eq 8 19 = false → False := hr4_of hnorain 1 3 2 4 6 rfl
  have hr4141 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 4 = false → R.eq 12 2 = false → R.eq 12 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 5 2 1 3 rfl
  have hr4143 : R.eq 8 19 = false → R.eq 8 20 = false → R.eq 8 13 = false → R.eq 19 20 = false → R.eq 19 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 2 4 6 5 3 rfl
  have hr4014 : R.eq 19 18 = false → R.eq 19 3 = false → R.eq 19 1 = false → R.eq 18 3 = false → R.eq 18 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 4 6 3 0 2 rfl
  have hr4003 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 6 5 3 0 rfl
  have hr4015 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have c4166 : R.eq 5 7 = false → R.eq 7 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4033; let u2 := hm4059; hr4013 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4175 : R.eq 7 12 = false → R.eq 7 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4031; let u2 := hm4055; hr4038 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4176 : R.eq 4 8 = false → R.eq 5 11 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4067; let u2 := hm4085; hr4039 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c4185 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4043; let u1 := hm4099; let u2 := hm4114; hr4052 u0 a0 a1 u2 a2 u1
  have c4192 : R.eq 1 4 = false → R.eq 3 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm3991; let u1 := hm4024; let u2 := hm4146; hr4062 (R.symmF u0) (R.symmF a0) a2 (R.symmF u2) a1 u1
  have c4195 : R.eq 1 18 = false → R.eq 1 19 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4119; let u2 := hm4125; hr4066 u0 a1 a0 u1 a2 (R.symmF u2)
  have c4199 : R.eq 0 20 = false → R.eq 1 11 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4048; let u1 := hm4086; let u2 := hm4105; hr4071 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4206 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4099; let u2 := hm4119; hr4080 u0 a0 a1 u2 a2 u1
  have c4226 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4000; let u2 := hm4025; hr4108 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4234 : R.eq 7 13 = false → R.eq 7 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4064; let u1 := hm4077; let u2 := hm4142; hr4120 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4237 : R.eq 1 9 = false → R.eq 1 13 = false → R.eq 6 13 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4064; let u2 := hm4134; hr4124 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4243 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4033; let u2 := hm4099; let u3 := hm4119; let u4 := hm4142; let u5 := R.symm 19 13 (r4_1 hr3996 u2 (R.symmF a0) (R.symmF u4) (R.symmF a1) (R.symmF u0)); let u6 := R.transF1 u5 u3; hr4148 (R.symmF u4) (R.symmF a1) (R.symmF a2) (R.symmF u0) (R.symmF u6) u1
  have c4244 : R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4057; let u1 := hm4059; let u2 := hm4107; hr4136 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4247 : R.eq 3 7 = false → R.eq 3 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm3991; let u1 := hm4030; let u2 := hm4128; hr4139 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4248 : R.eq 4 8 = false → R.eq 4 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4067; let u2 := hm4119; hr4140 u1 a0 a1 u0 a2 u2
  have c4249 : R.eq 2 20 = false → R.eq 4 12 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4055; let u2 := hm4089; hr4141 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4250 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4099; let u1 := hm4119; let u2 := hm4142; hr4143 u1 a1 a0 u0 (R.symmF a2) (R.symmF u2)
  have c4254 : R.eq 5 20 = false → R.eq 8 13 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := of_f (fun u_h => c4250 a1 a2 u_h); let u2 := R.transF1 (R.symm 13 19 u1) u0; c4243 u2 a0 a2
  have c4268 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3993; let u1 := hm4024; let u2 := hm4046; let u3 := hm4059; let u4 := hm4083; let u5 := hm4112; let u6 := hm4119; let u7 := hm4121; let u8 := hm4125; let u9 := hm4146; let u10 := R.transF1 (R.symm 18 20 a1) u3; let u11 := R.transF1 (R.symm 13 19 a0) u7; let u12 := R.transF1 a0 u6; let u13 := of_f (fun u_h => c4254 u10 u12 u_h); let u14 := R.transF1 (R.symm 8 20 u13) u1; let u15 := R.transF1 (R.symm 8 20 u13) u4; let u16 := of_f (fun u_h => c4226 u_h u14 u15); let u17 := R.transF2 (R.symm 1 14 u16) u5; let u18 := R.transF1 a1 u0; let u19 := R.transF2 (R.symm 1 14 u16) u18; hr4014 (R.symmF u8) (R.symmF u11) (R.symmF u17) (R.symmF u2) (R.symmF u19) (R.symmF u9)
  have c4269 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3993; let u1 := hm4005; let u2 := hm4046; let u3 := hm4059; let u4 := hm4067; let u5 := hm4099; let u6 := hm4112; let u7 := hm4114; let u8 := hm4121; let u9 := hm4130; let u10 := hm4142; let u11 := of_t (fun u_h => c4268 u_h a0); let u12 := R.transF1 (R.symm 18 20 a0) u2; let u13 := R.transF1 (R.symm 18 20 a0) u9; let u14 := R.transF1 (R.symm 18 20 a0) u3; let u15 := R.symm 19 5 (r4_2 hr3996 u5 (R.symmF u11) (R.symmF u10) (R.symmF u14) (R.symmF u1)); let u16 := R.symm 19 3 (r4_2 hr4003 u5 (R.symmF u11) (R.symmF u10) (R.symmF u12) (R.symmF u8)); let u17 := R.transF1 (R.symm 5 19 u15) u4; let u18 := R.transF2 (R.symm 3 19 u16) (R.symmF u6); let u19 := of_f (fun u_h => c4185 u17 u_h u13); let u20 := R.transF2 (R.symm 4 20 u19) (R.symmF u0); let u21 := of_f (fun u_h => c4247 u_h u18 u20); let u22 := R.transF2 u21 u12; let u23 := R.transF2 u21 u8; c4234 u23 u22 u13
  have c4270 : R.eq 8 20 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4024; let u1 := hm4083; let u2 := hm4112; let u3 := hm4119; let u4 := hm4125; let u5 := of_t (fun u_h => c4269 u_h); let u6 := R.transF1 (R.symm 8 20 a0) u0; let u7 := R.transF1 (R.symm 8 20 a0) u1; let u8 := R.transF2 (R.symm 8 20 a0) (R.symmF u5); let u9 := of_f (fun u_h => c4226 u_h u6 u7); let u10 := R.transF2 (R.symm 1 14 u9) u2; let u11 := R.transF2 (R.symm 1 14 u9) a1; c4195 u11 u10 u8
  have c4271 : R.eq 8 13 = true → R.eq 8 20 = false → False := fun a0 a1 => let u0 := hm4024; let u1 := hm4031; let u2 := hm4043; let u3 := hm4083; let u4 := hm4099; let u5 := hm4113; let u6 := hm4114; let u7 := hm4119; let u8 := hm4121; let u9 := hm4134; let u10 := hm4146; let u11 := R.transF1 (R.symm 8 13 a0) u0; let u12 := R.transF1 a0 u8; let u13 := R.transF1 (R.symm 8 13 a0) u3; let u14 := of_f (fun u_h => c4237 u_h u11 u13); let u15 := R.transF2 (R.symm 1 9 u14) (R.symmF u2); let u16 := R.transF2 (R.symm 1 9 u14) u6; let u17 := of_f (fun u_h => c4192 u15 u12 u_h); let u18 := R.transF2 (R.symm 4 8 u17) u1; let u19 := of_f (fun u_h => c4206 u16 u_h a1); let u20 := R.transF2 (R.symm 4 8 u17) a1; let u21 := of_f (fun u_h => c4249 u_h u18 u20); R.transC u19 (R.symm 2 20 u21) u5
  have c4272 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3993; let u1 := hm4005; let u2 := hm4059; let u3 := hm4112; let u4 := hm4125; let u5 := of_t (fun u_h => c4270 u_h a0); let u6 := of_t (fun u_h => c4271 u_h u5); let u7 := of_f (fun u_h => c4250 u6 u5 u_h); let u8 := of_f (fun u_h => c4254 u_h u6 u5); let u9 := R.transF1 (R.symm 13 19 u7) u1; let u10 := R.transF2 (R.symm 5 20 u8) (R.symmF u0); hr4015 u3 a0 (R.symmF u10) (R.symmF u4) (R.symmF u9) (R.symmF u2)
  have c4278 : R.eq 8 13 = false → R.eq 8 20 = false → False := fun a0 a1 => let u0 := hm4002; let u1 := hm4005; let u2 := hm4024; let u3 := hm4030; let u4 := hm4031; let u5 := hm4046; let u6 := hm4048; let u7 := hm4055; let u8 := hm4067; let u9 := hm4085; let u10 := hm4086; let u11 := hm4105; let u12 := hm4107; let u13 := hm4112; let u14 := hm4146; let u15 := of_f (fun u_h => c4272 u_h); let u16 := R.transF1 u15 u5; let u17 := of_f (fun u_h => c4250 a0 a1 u_h); let u18 := of_f (fun u_h => c4254 u_h a0 a1); let u19 := R.transF1 (R.symm 13 19 u17) u1; let u20 := R.transF1 (R.symm 5 20 u18) u12; let u21 := R.transF1 (R.symm 5 20 u18) u8; let u22 := R.transF2 (R.symm 5 20 u18) (R.symmF u6); let u23 := of_f (fun u_h => c4249 u20 u_h u21); let u24 := R.transF2 (R.symm 4 12 u23) (R.symmF u4); let u25 := R.transF1 (R.symm 4 12 u23) (R.symmF u3); let u26 := of_f (fun u_h => c4176 u24 u22 u_h); let u27 := of_f (fun u_h => c4248 u24 u_h u19); let u28 := of_f (fun u_h => c4175 u25 u_h a1); let u29 := R.transF1 (R.symm 8 11 u26) u2; let u30 := R.transF2 (R.symm 4 19 u27) (R.symmF u13); let u31 := R.transF1 (R.symm 7 20 u28) u0; let u32 := of_f (fun u_h => c4247 u_h u16 u30); let u33 := of_f (fun u_h => c4199 u31 u29 u_h); let u34 := R.trans 3 7 20 u32 u28; R.transC u33 (R.symm 3 20 u34) u14
  have c4279 : R.eq 8 20 = false → False := fun a0 => let u0 := of_f (fun u_h => c4278 u_h a0); c4271 u0 a0
  exact let u0 := hm4002; let u1 := hm4024; let u2 := hm4033; let u3 := hm4059; let u4 := hm4083; let u5 := hm4086; let u6 := hm4113; let u7 := hm4128; let u8 := of_t (fun u_h => c4269 u_h); let u9 := of_f (fun u_h => c4272 u_h); let u10 := R.transF1 (R.symm 14 18 u9) u7; let u11 := of_f (fun u_h => c4279 u_h); let u12 := R.transF1 (R.symm 8 20 u11) u1; let u13 := R.transF1 (R.symm 8 20 u11) u4; let u14 := R.transF2 (R.symm 8 20 u11) (R.symmF u8); let u15 := of_f (fun u_h => c4226 u_h u12 u13); let u16 := of_f (fun u_h => c4166 u_h u10 u14); let u17 := R.transF1 (R.symm 1 14 u15) u5; let u18 := R.transF1 (R.symm 1 14 u15) (R.symmF u6); let u19 := R.transF1 u16 u0; let u20 := R.transF1 (R.symm 14 18 u9) u17; let u21 := R.transF1 (R.symm 14 18 u9) u18; c4244 u19 u20 u21

theorem bad24_81 : ¬ PathGood 2 4 (codeToTourney 7 528901) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 528901 c
  have hm4019 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4038 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4120 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4057 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4068 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4083 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm4002 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4128 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4059 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4027 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4058 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4080 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4061 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4077 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4032 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4099 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4117 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4007 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4008 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4044 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4079 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4081 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4093 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4109 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4130 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4064 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4102 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4090 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4131 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4101 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4119 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4123 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4135 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hr4031 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4071 : R.eq 0 2 = false → R.eq 0 12 = false → R.eq 0 14 = false → R.eq 2 12 = false → R.eq 2 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 0 1 2 5 4 rfl
  have hr4084 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 6 = false → R.eq 12 14 = false → R.eq 12 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 2 5 4 0 rfl
  have hr4085 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4095 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 4 2 0 1 rfl
  have hr4096 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 3 4 1 2 rfl
  have hr4097 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4035 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4003 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 14 = false → R.eq 12 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 2 5 4 6 rfl
  have hr4029 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have hr4005 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr4000 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4018 : R.eq 18 5 = false → R.eq 18 1 = false → R.eq 18 0 = false → R.eq 5 1 = false → R.eq 5 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 3 2 0 1 rfl
  have c4148 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4038; let u2 := hm4120; hr4031 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4166 : R.eq 0 12 = false → R.eq 0 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm4057; let u1 := hm4068; let u2 := hm4083; hr4071 u0 a0 a1 u2 a2 u1
  have c4171 : R.eq 5 6 = false → R.eq 6 12 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4068; let u2 := hm4128; hr4084 u2 a2 a0 u1 (R.symmF a1) (R.symmF u0)
  have c4172 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4059; let u1 := hm4068; let u2 := hm4128; hr4085 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4179 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4058; let u2 := hm4080; hr4095 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4180 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4061; let u1 := hm4077; let u2 := hm4120; hr4096 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4181 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4099; let u2 := hm4117; hr4097 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4213 : R.eq 13 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4007; let u1 := hm4008; let u2 := hm4038; let u3 := hm4044; let u4 := hm4068; let u5 := hm4079; let u6 := hm4081; let u7 := hm4083; let u8 := hm4093; let u9 := hm4099; let u10 := hm4109; let u11 := hm4117; let u12 := hm4128; let u13 := hm4130; let u14 := R.transF1 (R.symm 13 19 a0) u10; let u15 := R.transF1 (R.symm 13 19 a0) u8; let u16 := R.transF1 (R.symm 13 19 a0) u5; let u17 := R.transF1 (R.symm 13 19 a0) u0; let u18 := R.symm 14 3 (r4_2 hr4035 u9 a1 (R.symmF u11) (R.symmF u14) (R.symmF u3)); let u19 := of_f (fun u_h => c4181 u_h u15 a1); let u20 := r4_1 hr4003 u12 u17 u4 u16 u9; let u21 := R.transF1 (R.symm 3 14 u18) u6; let u22 := R.transF1 (R.symm 4 14 u19) u1; let u23 := R.transF1 (R.symm 5 14 u20) u13; let u24 := of_f (fun u_h => c4179 u_h u21 u23); let u25 := of_f (fun u_h => c4166 u_h u21 u22); R.transC (R.symm 0 8 u24) u25 u2
  have c4215 : R.eq 12 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4064; let u1 := hm4068; let u2 := hm4079; let u3 := hm4099; let u4 := hm4102; let u5 := hm4117; let u6 := hm4120; let u7 := of_t (fun u_h => c4213 u_h a1); let u8 := R.symm 12 9 (r4_1 hr4029 u2 a0 (R.symmF u0) u7 u4); let u9 := r4_2 hr4005 u1 a0 u3 a1 (R.symmF u5); R.transC u8 u9 u6
  have c4216 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3997; let u1 := hm4007; let u2 := hm4090; let u3 := hm4117; let u4 := hm4128; let u5 := hm4131; let u6 := of_t (fun u_h => c4213 u_h a0); let u7 := of_f (fun u_h => c4215 u_h a0); let u8 := R.transF2 (R.symm 12 19 u7) (R.symmF u3); let u9 := R.transF1 (R.symm 12 19 u7) u4; let u10 := of_f (fun u_h => c4172 u_h u8 a0); let u11 := R.symm 20 5 (r4_4 hr4000 u2 (R.symmF u6) (R.symmF u9) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u10) u11 u0
  exact let u0 := hm4038; let u1 := hm4057; let u2 := hm4058; let u3 := hm4059; let u4 := hm4068; let u5 := hm4080; let u6 := hm4083; let u7 := hm4101; let u8 := hm4119; let u9 := hm4120; let u10 := hm4123; let u11 := hm4128; let u12 := hm4130; let u13 := hm4135; let u14 := of_f (fun u_h => c4216 u_h); let u15 := R.transF1 (R.symm 14 18 u14) u4; let u16 := R.transF1 (R.symm 14 18 u14) u2; let u17 := R.transF1 (R.symm 14 18 u14) u8; let u18 := R.transF1 u14 u3; let u19 := of_f (fun u_h => c4148 u16 u_h u15); let u20 := R.transF1 (R.symm 9 12 u19) u10; let u21 := R.transF1 u19 u6; let u22 := of_f (fun u_h => c4171 u_h u20 u18); let u23 := of_f (fun u_h => c4180 u21 u_h u17); let u24 := R.transF1 u22 u13; let u25 := R.transF1 (R.symm 2 18 u23) u1; let u26 := R.transF1 (R.symm 2 18 u23) u7; hr4018 (R.symmF u3) (R.symmF u26) (R.symmF u25) (R.symmF u12) (R.symmF u24) (R.symmF u5)

theorem bad24_82 : ¬ PathGood 2 4 (codeToTourney 7 528908) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 528908 c
  have hm4028 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4049 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4152 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4011 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4104 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4150 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4075 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4090 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4164 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4078 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4097 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4046 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4125 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4148 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4127 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4016 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4017 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4101 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4108 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4118 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4133 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4166 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4168 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4088 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4128 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4002 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4113 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4167 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4062 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4063 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4074 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4076 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm4107 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm4182 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hr4045 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4052 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 3 = false → R.eq 7 0 = false → R.eq 7 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 5 4 1 0 3 rfl
  have hr4110 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4122 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 3 4 1 2 rfl
  have hr4123 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4149 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 5 4 1 2 0 rfl
  have hr4012 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 14 = false → R.eq 12 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 2 5 4 6 rfl
  have hr4043 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have hr4014 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr4005 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr3998 : R.eq 3 5 = false → R.eq 3 12 = false → R.eq 3 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 0 3 2 5 4 rfl
  have hr4033 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 7 = false → R.eq 12 14 = false → R.eq 12 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 2 5 4 1 rfl
  have hr4015 : R.eq 16 0 = false → R.eq 16 3 = false → R.eq 16 5 = false → R.eq 0 3 = false → R.eq 0 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 6 1 0 3 2 rfl
  have c4192 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4049; let u2 := hm4152; hr4045 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4194 : R.eq 0 14 = false → R.eq 3 7 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4104; let u2 := hm4150; hr4052 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4225 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4075; let u1 := hm4090; let u2 := hm4164; hr4110 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4233 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4078; let u1 := hm4097; let u2 := hm4152; hr4122 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4234 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4046; let u1 := hm4125; let u2 := hm4148; hr4123 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4255 : R.eq 1 7 = false → R.eq 1 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm4078; let u1 := hm4127; let u2 := hm4150; hr4149 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4280 : R.eq 13 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4016; let u1 := hm4017; let u2 := hm4090; let u3 := hm4101; let u4 := hm4104; let u5 := hm4108; let u6 := hm4118; let u7 := hm4125; let u8 := hm4133; let u9 := hm4148; let u10 := hm4150; let u11 := hm4164; let u12 := hm4166; let u13 := hm4168; let u14 := R.transF1 (R.symm 13 19 a0) u3; let u15 := R.transF1 (R.symm 13 19 a0) u6; let u16 := R.transF1 (R.symm 13 19 a0) u0; let u17 := r4_1 hr4012 u11 u16 u2 u14 u7; let u18 := of_f (fun u_h => c4234 u_h u15 a1); let u19 := R.transF1 (R.symm 5 14 u17) u12; let u20 := R.transF1 (R.symm 5 14 u17) u5; let u21 := R.transF1 (R.symm 4 14 u18) u8; let u22 := R.transF1 (R.symm 4 14 u18) u1; let u23 := of_f (fun u_h => c4194 u21 u_h u20); let u24 := of_f (fun u_h => c4255 u_h u19 u22); R.transC u24 (R.symm 3 7 u23) u13
  have c4282 : R.eq 12 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4088; let u1 := hm4090; let u2 := hm4101; let u3 := hm4125; let u4 := hm4128; let u5 := hm4148; let u6 := hm4152; let u7 := of_t (fun u_h => c4280 u_h a1); let u8 := R.symm 12 9 (r4_1 hr4043 u2 a0 (R.symmF u0) u7 u4); let u9 := r4_2 hr4014 u1 a0 u3 a1 (R.symmF u5); R.transC u8 u9 u6
  have c4283 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4002; let u1 := hm4016; let u2 := hm4113; let u3 := hm4148; let u4 := hm4164; let u5 := hm4167; let u6 := of_t (fun u_h => c4280 u_h a0); let u7 := of_f (fun u_h => c4282 u_h a0); let u8 := R.transF2 (R.symm 12 19 u7) (R.symmF u3); let u9 := R.transF1 (R.symm 12 19 u7) u4; let u10 := of_f (fun u_h => c4225 u_h u8 a0); let u11 := R.symm 20 5 (r4_4 hr4005 u2 (R.symmF u6) (R.symmF u9) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u10) u11 u0
  exact let u0 := hm4011; let u1 := hm4049; let u2 := hm4062; let u3 := hm4063; let u4 := hm4074; let u5 := hm4075; let u6 := hm4076; let u7 := hm4090; let u8 := hm4097; let u9 := hm4104; let u10 := hm4107; let u11 := hm4108; let u12 := hm4125; let u13 := hm4128; let u14 := hm4150; let u15 := hm4152; let u16 := hm4164; let u17 := hm4182; let u18 := of_f (fun u_h => c4283 u_h); let u19 := R.transF1 (R.symm 14 18 u18) u7; let u20 := R.transF1 (R.symm 14 18 u18) u4; let u21 := R.transF1 u18 u5; let u22 := R.transF1 (R.symm 14 18 u18) u14; let u23 := of_f (fun u_h => c4192 u20 u_h u19); let u24 := R.transF2 u23 u13; let u25 := R.transF1 (R.symm 9 12 u23) u6; let u26 := R.transF1 u23 u10; let u27 := R.transF1 (R.symm 9 12 u23) u8; let u28 := r4_2 hr4012 u16 u21 u7 u24 u12; let u29 := r4_2 hr3998 u11 u25 u16 u21 u7; let u30 := of_f (fun u_h => c4233 u26 u_h u22); let u31 := r4_2 hr4033 u16 u21 u7 (R.symmF u27) (R.symmF u14); let u32 := R.transF2 (R.symm 5 19 u28) (R.symmF u3); let u33 := R.trans 3 14 18 u29 u18; let u34 := R.transF1 (R.symm 2 18 u30) (R.symmF u2); let u35 := R.transF1 u31 u0; let u36 := R.transF2 (R.symm 3 18 u33) (R.symmF u34); hr4015 (R.symmF u17) (R.symmF u36) (R.symmF u32) u9 u35 u11

theorem bad24_83 : ¬ PathGood 2 4 (codeToTourney 7 561668) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 561668 c
  have hm4032 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4055 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4172 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4011 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4170 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4181 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4085 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4098 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4187 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4049 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4142 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4168 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4088 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4145 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4021 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4111 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4146 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4017 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4018 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4019 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4026 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4070 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4115 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4132 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4151 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4155 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4190 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4096 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4000 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4127 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4191 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4009 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4056 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4082 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4100 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4134 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4178 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hr4054 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4068 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 15 = false → R.eq 7 0 = false → R.eq 7 15 = false → R.eq 0 15 = false → False := hr4_of hnorain 5 4 1 0 6 rfl
  have hr4122 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4138 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4169 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 5 4 1 2 0 rfl
  have hr4200 : R.eq 9 19 = false → R.eq 9 17 = false → R.eq 9 1 = false → R.eq 19 17 = false → R.eq 19 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 3 4 6 2 0 rfl
  have hr4012 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 14 = false → R.eq 12 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 2 5 4 6 rfl
  have hr4053 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4046 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have hr4014 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr4005 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr3999 : R.eq 12 14 = false → R.eq 12 6 = false → R.eq 12 15 = false → R.eq 14 6 = false → R.eq 14 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 2 5 4 0 6 rfl
  have c4224 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4055; let u2 := hm4172; hr4054 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4234 : R.eq 0 14 = false → R.eq 7 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4170; let u2 := hm4181; hr4068 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4263 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4085; let u1 := hm4098; let u2 := hm4187; hr4122 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4275 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4049; let u1 := hm4142; let u2 := hm4168; hr4138 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4300 : R.eq 1 7 = false → R.eq 1 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4145; let u2 := hm4170; hr4169 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4324 : R.eq 1 9 = false → R.eq 1 19 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4111; let u2 := hm4146; hr4200 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4331 : R.eq 13 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4017; let u1 := hm4018; let u2 := hm4019; let u3 := hm4026; let u4 := hm4070; let u5 := hm4098; let u6 := hm4115; let u7 := hm4132; let u8 := hm4142; let u9 := hm4151; let u10 := hm4155; let u11 := hm4168; let u12 := hm4170; let u13 := hm4181; let u14 := hm4187; let u15 := hm4190; let u16 := R.transF1 (R.symm 13 19 a0) u10; let u17 := R.transF1 (R.symm 13 19 a0) u6; let u18 := R.transF1 (R.symm 13 19 a0) u7; let u19 := R.transF1 (R.symm 13 19 a0) u0; let u20 := r4_1 hr4012 u14 u19 u5 u17 u8; let u21 := R.symm 14 3 (r4_2 hr4053 u8 a1 (R.symmF u11) (R.symmF u16) (R.symmF u4)); let u22 := of_f (fun u_h => c4275 u_h u18 a1); let u23 := R.transF1 (R.symm 5 14 u20) u15; let u24 := R.transF2 u21 u2; let u25 := R.transF1 (R.symm 4 14 u22) u9; let u26 := R.transF1 (R.symm 4 14 u22) u1; let u27 := of_f (fun u_h => c4300 u_h u23 u26); let u28 := of_f (fun u_h => c4234 u25 u_h u24); R.transC u27 u28 u3
  have c4333 : R.eq 12 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4096; let u1 := hm4098; let u2 := hm4115; let u3 := hm4142; let u4 := hm4146; let u5 := hm4168; let u6 := hm4172; let u7 := of_t (fun u_h => c4331 u_h a1); let u8 := R.symm 12 9 (r4_1 hr4046 u2 a0 (R.symmF u0) u7 u4); let u9 := r4_2 hr4014 u1 a0 u3 a1 (R.symmF u5); R.transC u8 u9 u6
  have c4334 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4000; let u1 := hm4017; let u2 := hm4127; let u3 := hm4168; let u4 := hm4187; let u5 := hm4191; let u6 := of_t (fun u_h => c4331 u_h a0); let u7 := of_f (fun u_h => c4333 u_h a0); let u8 := R.transF2 (R.symm 12 19 u7) (R.symmF u3); let u9 := R.transF1 (R.symm 12 19 u7) u4; let u10 := of_f (fun u_h => c4263 u_h u8 a0); let u11 := R.symm 20 5 (r4_4 hr4005 u2 (R.symmF u6) (R.symmF u9) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u10) u11 u0
  exact let u0 := hm4009; let u1 := hm4026; let u2 := hm4055; let u3 := hm4056; let u4 := hm4082; let u5 := hm4085; let u6 := hm4098; let u7 := hm4100; let u8 := hm4134; let u9 := hm4142; let u10 := hm4146; let u11 := hm4172; let u12 := hm4178; let u13 := hm4187; let u14 := hm4190; let u15 := of_f (fun u_h => c4334 u_h); let u16 := R.transF2 (R.symm 14 18 u15) (R.symmF u3); let u17 := R.transF1 (R.symm 14 18 u15) u6; let u18 := R.transF1 (R.symm 14 18 u15) u4; let u19 := R.transF1 u15 u5; let u20 := of_f (fun u_h => c4224 u18 u_h u17); let u21 := R.transF2 u20 u10; let u22 := R.transF1 (R.symm 9 12 u20) u12; let u23 := R.transF2 (R.symm 9 12 u20) u8; let u24 := r4_2 hr4012 u13 u19 u6 u21 u9; let u25 := r4_2 hr3999 u6 (R.symmF u22) (R.symmF u0) u16 u7; let u26 := R.transF1 (R.symm 5 19 u24) u14; let u27 := R.transF1 u25 u1; let u28 := of_f (fun u_h => c4324 u_h u26 u23); R.transC u28 u20 u27

theorem bad24_84 : ¬ PathGood 2 4 (codeToTourney 7 528914) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 528914 c
  have hm4023 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4043 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4149 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4011 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4044 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4067 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4032 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4154 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4068 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4076 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4160 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4025 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4066 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4092 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4042 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4077 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4073 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4097 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4120 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4121 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm3991 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4010 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4052 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4056 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4088 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm4098 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4099 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4119 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4125 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4127 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4134 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4144 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm4145 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4167 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4128 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm3994 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4111 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4164 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4001 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4003 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4091 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hr4038 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4045 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 4 = false → R.eq 8 2 = false → R.eq 8 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 5 4 2 1 3 rfl
  have hr4089 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 1 = false → R.eq 9 6 = false → R.eq 9 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 3 4 0 2 rfl
  have hr4104 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4108 : R.eq 19 17 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 6 2 1 0 rfl
  have hr4129 : R.eq 7 4 = false → R.eq 7 5 = false → R.eq 7 12 = false → R.eq 4 5 = false → R.eq 4 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 4 1 3 2 5 rfl
  have hr4140 : R.eq 17 12 = false → R.eq 17 13 = false → R.eq 17 9 = false → R.eq 12 13 = false → R.eq 12 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 6 2 5 3 4 rfl
  have hr4156 : R.eq 18 5 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 3 2 1 0 rfl
  have hr4007 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr4041 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4004 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 14 = false → R.eq 12 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 2 5 4 6 rfl
  have hr4020 : R.eq 19 18 = false → R.eq 19 3 = false → R.eq 19 1 = false → R.eq 18 3 = false → R.eq 18 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 4 6 3 0 2 rfl
  have hr4070 : R.eq 17 12 = false → R.eq 17 11 = false → R.eq 17 4 = false → R.eq 12 11 = false → R.eq 12 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 6 2 5 1 3 rfl
  have hr4035 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have hr3997 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have c4186 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4043; let u2 := hm4149; hr4038 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4187 : R.eq 2 14 = false → R.eq 4 8 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4044; let u2 := hm4067; hr4045 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4214 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4149; let u2 := hm4154; hr4089 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4224 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4068; let u1 := hm4076; let u2 := hm4160; hr4104 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4228 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4066; let u2 := hm4092; hr4108 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4242 : R.eq 4 12 = false → R.eq 5 7 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm4042; let u1 := hm4077; let u2 := hm4160; hr4129 (R.symmF u0) (R.symmF a1) a2 u1 a0 u2
  have c4252 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4073; let u1 := hm4097; let u2 := hm4120; hr4140 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c4262 : R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4066; let u1 := hm4068; let u2 := hm4121; hr4156 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4282 : R.eq 13 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3991; let u1 := hm4010; let u2 := hm4043; let u3 := hm4052; let u4 := hm4056; let u5 := hm4067; let u6 := hm4076; let u7 := hm4088; let u8 := hm4092; let u9 := hm4097; let u10 := hm4098; let u11 := hm4099; let u12 := hm4119; let u13 := hm4120; let u14 := hm4121; let u15 := hm4125; let u16 := hm4127; let u17 := hm4134; let u18 := hm4144; let u19 := hm4145; let u20 := hm4149; let u21 := hm4160; let u22 := hm4167; let u23 := R.transF1 (R.symm 13 19 a0) u17; let u24 := R.transF2 (R.symm 13 19 a0) (R.symmF u8); let u25 := R.transF1 (R.symm 13 19 a0) u9; let u26 := r4_2 hr4007 u6 u25 u15 a1 (R.symmF u19); let u27 := R.transF1 u26 u20; let u28 := R.transF1 (R.symm 13 19 a0) u1; let u29 := R.symm 14 3 (r4_2 hr4041 u15 a1 (R.symmF u19) (R.symmF u23) (R.symmF u4)); let u30 := of_f (fun u_h => c4252 u27 u_h u24); let u31 := R.transF1 (R.symm 12 18 u26) u18; let u32 := r4_1 hr4004 u21 u28 u6 u25 u15; let u33 := R.transF1 (R.symm 3 14 u29) (R.symmF u0); let u34 := R.transF1 (R.symm 9 17 u30) u3; let u35 := R.symm 19 1 (r4_2 hr4020 (R.symmF u19) (R.symmF u23) (R.symmF u4) (R.symmF u31) (R.symmF u22)); let u36 := R.transF1 (R.symm 5 14 u32) u14; let u37 := R.transF1 (R.symm 1 19 u35) u11; let u38 := R.transF1 (R.symm 1 19 u35) (R.symmF u16); let u39 := of_f (fun u_h => c4187 u36 u_h u33); let u40 := of_f (fun u_h => c4228 u_h u37 u38); let u41 := R.transF2 (R.symm 4 8 u39) u2; let u42 := R.transF1 (R.symm 0 17 u40) (R.symmF u12); hr4070 (R.symmF u13) (R.symmF u42) (R.symmF u34) (R.symmF u7) (R.symmF u41) (R.symmF u10)
  have c4284 : R.eq 12 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4073; let u1 := hm4076; let u2 := hm4097; let u3 := hm4125; let u4 := hm4128; let u5 := hm4145; let u6 := hm4149; let u7 := of_t (fun u_h => c4282 u_h a1); let u8 := R.symm 12 9 (r4_1 hr4035 u2 a0 (R.symmF u0) u7 u4); let u9 := r4_2 hr4007 u1 a0 u3 a1 (R.symmF u5); R.transC u8 u9 u6
  have c4285 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3994; let u1 := hm4010; let u2 := hm4111; let u3 := hm4145; let u4 := hm4160; let u5 := hm4164; let u6 := of_t (fun u_h => c4282 u_h a0); let u7 := of_f (fun u_h => c4284 u_h a0); let u8 := R.transF2 (R.symm 12 19 u7) (R.symmF u3); let u9 := R.transF1 (R.symm 12 19 u7) u4; let u10 := of_f (fun u_h => c4224 u_h u8 a0); let u11 := R.symm 20 5 (r4_4 hr3997 u2 (R.symmF u6) (R.symmF u9) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u10) u11 u0
  exact let u0 := hm4001; let u1 := hm4003; let u2 := hm4043; let u3 := hm4052; let u4 := hm4067; let u5 := hm4076; let u6 := hm4091; let u7 := hm4099; let u8 := hm4127; let u9 := hm4144; let u10 := hm4149; let u11 := hm4154; let u12 := hm4160; let u13 := of_f (fun u_h => c4285 u_h); let u14 := R.transF1 (R.symm 14 18 u13) u0; let u15 := R.transF1 (R.symm 14 18 u13) u5; let u16 := R.transF1 (R.symm 14 18 u13) u4; let u17 := of_f (fun u_h => c4186 u16 u_h u15); let u18 := R.transF1 u17 u9; let u19 := R.transF1 (R.symm 9 12 u17) u3; let u20 := R.transF1 (R.symm 9 12 u17) u6; let u21 := of_f (fun u_h => c4214 u18 u_h u14); let u22 := of_f (fun u_h => c4242 u19 u_h u20); let u23 := R.transF1 (R.symm 1 18 u21) u7; let u24 := R.transF1 (R.symm 1 18 u21) (R.symmF u8); let u25 := R.transF1 u22 u1; c4262 u25 u23 u24

theorem bad24_85 : ¬ PathGood 2 4 (codeToTourney 7 528976) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 528976 c
  have hm4021 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4044 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4169 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4008 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4052 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4149 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm3993 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4029 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4073 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4072 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4142 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4191 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4075 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4091 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4180 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4043 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4093 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4027 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4157 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4187 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4012 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4107 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4111 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4007 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4031 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4056 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4112 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4136 : R.eq 6 19 = false := hm2_of hnomono 0 4 6 rfl
  have hm4145 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4166 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4186 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4088 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4129 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm3998 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4106 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4138 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hr4039 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4048 : R.eq 2 4 = false → R.eq 2 9 = false → R.eq 2 19 = false → R.eq 4 9 = false → R.eq 4 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 1 3 4 6 rfl
  have hr4071 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4097 : R.eq 5 2 = false → R.eq 5 0 = false → R.eq 5 6 = false → R.eq 2 0 = false → R.eq 2 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 3 2 1 0 4 rfl
  have hr4118 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4150 : R.eq 7 4 = false → R.eq 7 5 = false → R.eq 7 12 = false → R.eq 4 5 = false → R.eq 4 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 4 1 3 2 5 rfl
  have hr4153 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 6 = false → R.eq 13 3 = false → R.eq 13 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 6 5 3 0 4 rfl
  have hr4194 : R.eq 9 19 = false → R.eq 9 17 = false → R.eq 9 1 = false → R.eq 19 17 = false → R.eq 19 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 3 4 6 2 0 rfl
  have hr4201 : R.eq 12 13 = false → R.eq 12 3 = false → R.eq 12 6 = false → R.eq 13 3 = false → R.eq 13 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 2 5 3 0 4 rfl
  have hr4042 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4000 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 14 = false → R.eq 12 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 2 5 4 6 rfl
  have hr3995 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4003 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr4035 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have c4214 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4044; let u2 := hm4169; hr4039 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4217 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4052; let u2 := hm4149; hr4048 u0 a0 a1 u1 a2 u2
  have c4233 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4029; let u2 := hm4073; hr4071 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4246 : R.eq 0 5 = false → R.eq 2 6 = false → R.eq 5 6 = false → False := fun a0 a1 a2 => let u0 := hm4072; let u1 := hm4142; let u2 := hm4191; hr4097 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4259 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4075; let u1 := hm4091; let u2 := hm4180; hr4118 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4284 : R.eq 4 12 = false → R.eq 5 7 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm4043; let u1 := hm4093; let u2 := hm4180; hr4150 (R.symmF u0) (R.symmF a1) a2 u1 a0 u2
  have c4287 : R.eq 3 20 = false → R.eq 6 13 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4157; let u2 := hm4187; hr4153 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4319 : R.eq 1 9 = false → R.eq 1 19 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4107; let u2 := hm4149; hr4194 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4325 : R.eq 3 12 = false → R.eq 6 12 = false → R.eq 6 13 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4111; let u2 := hm4157; hr4201 u1 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u0
  have c4328 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3993; let u1 := hm4007; let u2 := hm4031; let u3 := hm4056; let u4 := hm4073; let u5 := hm4091; let u6 := hm4111; let u7 := hm4112; let u8 := hm4136; let u9 := hm4145; let u10 := hm4157; let u11 := hm4166; let u12 := hm4180; let u13 := hm4186; let u14 := hm4187; let u15 := R.transF1 (R.symm 13 19 a0) u10; let u16 := R.transF1 a0 u8; let u17 := R.transF1 (R.symm 13 19 a0) u6; let u18 := R.transF1 a1 u0; let u19 := R.symm 14 3 (r4_2 hr4042 u9 u18 (R.symmF u11) (R.symmF u15) (R.symmF u3)); let u20 := R.transF2 (R.symm 3 14 u19) u0; let u21 := of_f (fun u_h => c4287 u20 u16 u_h); let u22 := R.transF1 (R.symm 13 19 a0) u1; let u23 := r4_1 hr4000 u12 u22 u5 u17 u9; let u24 := R.transF1 (R.symm 6 20 u21) u2; let u25 := R.transF1 (R.symm 6 20 u21) (R.symmF u7); let u26 := R.transF1 (R.symm 5 14 u23) u13; c4233 u26 u24 u25
  have c4329 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3993; let u1 := hm4007; let u2 := hm4075; let u3 := hm4088; let u4 := hm4091; let u5 := hm4111; let u6 := hm4129; let u7 := hm4145; let u8 := hm4149; let u9 := hm4166; let u10 := hm4169; let u11 := hm4180; let u12 := hm4187; let u13 := of_t (fun u_h => c4328 u_h a0); let u14 := R.transF1 a0 u0; let u15 := R.transF1 (R.symm 18 20 a0) u2; let u16 := R.symm 19 5 (r4_2 hr3995 u6 (R.symmF u13) (R.symmF u12) (R.symmF u15) (R.symmF u1)); let u17 := R.transF1 (R.symm 5 19 u16) (R.symmF u11); let u18 := r4_2 hr4003 u4 u17 u7 u14 (R.symmF u9); let u19 := R.symm 12 9 (r4_1 hr4035 u5 u17 (R.symmF u3) u13 u8); R.transC u19 u18 u10
  have c4330 : R.eq 12 19 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4091; let u2 := hm4111; let u3 := hm4145; let u4 := hm4149; let u5 := hm4166; let u6 := hm4169; let u7 := r4_2 hr4003 u1 a0 u3 a2 (R.symmF u5); let u8 := R.symm 12 9 (r4_1 hr4035 u2 a0 (R.symmF u0) a1 u4); R.transC u8 u7 u6
  have c4331 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3993; let u1 := hm4007; let u2 := hm4129; let u3 := hm4166; let u4 := hm4180; let u5 := hm4187; let u6 := of_f (fun u_h => c4330 u_h a0 a1); let u7 := R.transF2 (R.symm 12 19 u6) (R.symmF u3); let u8 := R.transF1 (R.symm 12 19 u6) u4; let u9 := of_f (fun u_h => c4259 u_h u7 a1); let u10 := R.symm 20 5 (r4_4 hr3995 u2 (R.symmF a0) (R.symmF u8) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u9) u10 u0
  have c4332 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3993; let u1 := hm4056; let u2 := hm4091; let u3 := hm4111; let u4 := hm4136; let u5 := hm4145; let u6 := hm4157; let u7 := hm4166; let u8 := hm4187; let u9 := of_t (fun u_h => c4329 u_h); let u10 := of_f (fun u_h => c4331 u_h a0); let u11 := R.transF1 (R.symm 13 19 u10) u6; let u12 := R.transF1 u10 u4; let u13 := R.transF1 (R.symm 13 19 u10) u3; let u14 := R.symm 14 3 (r4_2 hr4042 u5 a0 (R.symmF u7) (R.symmF u11) (R.symmF u1)); let u15 := r4_2 hr4003 u2 u13 u5 a0 (R.symmF u7); let u16 := R.transF2 (R.symm 3 14 u14) u0; let u17 := R.transF2 (R.symm 3 14 u14) (R.symmF u2); let u18 := R.transF2 (R.symm 12 18 u15) u9; let u19 := of_f (fun u_h => c4287 u16 u12 u_h); let u20 := of_f (fun u_h => c4325 u17 u_h u12); R.transC (R.symm 6 12 u20) u19 u18
  exact let u0 := hm3998; let u1 := hm4031; let u2 := hm4044; let u3 := hm4052; let u4 := hm4073; let u5 := hm4075; let u6 := hm4091; let u7 := hm4093; let u8 := hm4106; let u9 := hm4136; let u10 := hm4138; let u11 := hm4142; let u12 := hm4145; let u13 := hm4149; let u14 := hm4169; let u15 := hm4180; let u16 := hm4186; let u17 := hm4191; let u18 := of_f (fun u_h => c4332 u_h); let u19 := R.transF1 (R.symm 14 18 u18) u6; let u20 := R.transF1 (R.symm 14 18 u18) u4; let u21 := R.transF1 u18 u5; let u22 := of_f (fun u_h => c4214 u20 u_h u19); let u23 := R.transF2 u22 u13; let u24 := R.transF2 (R.symm 9 12 u22) u10; let u25 := R.transF1 (R.symm 9 12 u22) u3; let u26 := R.transF1 (R.symm 9 12 u22) u8; let u27 := r4_2 hr4000 u15 u21 u6 u23 u12; let u28 := of_f (fun u_h => c4284 u25 u_h u26); let u29 := R.transF1 (R.symm 5 19 u27) u16; let u30 := R.transF2 (R.symm 5 19 u27) (R.symmF u9); let u31 := R.transF1 (R.symm 5 19 u27) u11; let u32 := R.transF1 (R.symm 5 19 u27) u7; let u33 := R.transF1 u28 u0; let u34 := of_f (fun u_h => c4319 u_h u29 u24); let u35 := of_f (fun u_h => c4217 u_h u31 u32); let u36 := of_f (fun u_h => c4246 u33 u_h u30); let u37 := R.transF1 (R.symm 1 9 u34) (R.symmF u1); R.transC (R.symm 2 6 u36) u35 u37

theorem bad24_86 : ¬ PathGood 2 4 (codeToTourney 7 561680) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 561680 c
  have hm3995 : R.eq 15 17 = false := hm2_of hnomono 0 6 2 rfl
  have hm4103 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4151 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4017 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4113 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm4029 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4055 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4188 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm3993 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4118 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm4128 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4056 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4087 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4015 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4125 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4175 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4092 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4204 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4102 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4194 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4208 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4005 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4030 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4060 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4075 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4077 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4086 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4107 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4120 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4142 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4150 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4159 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4163 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4185 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4195 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4014 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4071 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hr3996 : R.eq 15 17 = false → R.eq 15 12 = false → R.eq 15 14 = false → R.eq 17 12 = false → R.eq 17 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 0 6 2 5 4 rfl
  have hr4022 : R.eq 3 15 = false → R.eq 3 20 = false → R.eq 3 14 = false → R.eq 15 20 = false → R.eq 15 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 3 0 6 5 4 rfl
  have hr4054 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4072 : R.eq 12 11 = false → R.eq 12 4 = false → R.eq 12 3 = false → R.eq 11 4 = false → R.eq 11 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 2 5 1 3 0 rfl
  have hr4099 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr4105 : R.eq 8 2 = false → R.eq 8 4 = false → R.eq 8 3 = false → R.eq 2 4 = false → R.eq 2 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 4 2 1 3 0 rfl
  have hr4112 : R.eq 12 13 = false → R.eq 12 3 = false → R.eq 12 15 = false → R.eq 13 3 = false → R.eq 13 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 2 5 3 0 6 rfl
  have hr4133 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4173 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 6 = false → R.eq 13 9 = false → R.eq 13 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 6 5 3 4 0 rfl
  have hr4221 : R.eq 8 12 = false → R.eq 8 13 = false → R.eq 8 3 = false → R.eq 12 13 = false → R.eq 12 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 2 5 3 0 rfl
  have hr4052 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4010 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr3997 : R.eq 12 14 = false → R.eq 12 6 = false → R.eq 12 15 = false → R.eq 14 6 = false → R.eq 14 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 2 5 4 0 6 rfl
  have hr4117 : R.eq 17 12 = false → R.eq 17 13 = false → R.eq 17 3 = false → R.eq 12 13 = false → R.eq 12 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 6 2 5 3 0 rfl
  have hr4048 : R.eq 9 19 = false → R.eq 9 17 = false → R.eq 9 12 = false → R.eq 19 17 = false → R.eq 19 12 = false → R.eq 17 12 = false → False := hr4_of hnorain 3 4 6 2 5 rfl
  have hr4051 : R.eq 19 20 = false → R.eq 19 11 = false → R.eq 19 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 4 6 5 1 0 rfl
  have hr4001 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4044 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have c4229 : R.eq 12 15 = false → R.eq 14 15 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4103; let u2 := hm4151; hr3996 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4232 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4017; let u2 := hm4113; hr4022 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4242 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4029; let u1 := hm4055; let u2 := hm4188; hr4054 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4255 : R.eq 3 11 = false → R.eq 3 12 = false → R.eq 4 12 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4118; let u2 := hm4128; hr4072 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4272 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4056; let u2 := hm4087; hr4099 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4274 : R.eq 2 3 = false → R.eq 3 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4015; let u2 := hm4056; hr4105 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4280 : R.eq 3 12 = false → R.eq 12 15 = false → R.eq 13 15 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4125; let u2 := hm4175; hr4112 u1 (R.symmF a0) a1 (R.symmF u2) a2 u0
  have c4293 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4092; let u1 := hm4103; let u2 := hm4204; hr4133 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4327 : R.eq 6 13 = false → R.eq 6 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4102; let u1 := hm4194; let u2 := hm4208; hr4173 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4366 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4055; let u1 := hm4125; let u2 := hm4175; hr4221 u0 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u2)
  have c4372 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4005; let u2 := hm4017; let u3 := hm4030; let u4 := hm4055; let u5 := hm4060; let u6 := hm4075; let u7 := hm4077; let u8 := hm4086; let u9 := hm4087; let u10 := hm4103; let u11 := hm4107; let u12 := hm4120; let u13 := hm4125; let u14 := hm4128; let u15 := hm4142; let u16 := hm4150; let u17 := hm4151; let u18 := hm4159; let u19 := hm4163; let u20 := hm4175; let u21 := hm4185; let u22 := hm4188; let u23 := hm4194; let u24 := hm4195; let u25 := hm4208; let u26 := R.transF1 (R.symm 13 19 a0) u20; let u27 := R.transF2 (R.symm 13 19 a0) (R.symmF u12); let u28 := R.transF1 (R.symm 13 19 a0) u13; let u29 := R.transF1 a1 u0; let u30 := R.symm 14 3 (r4_2 hr4052 u18 u29 (R.symmF u21) (R.symmF u26) (R.symmF u6)); let u31 := r4_2 hr4010 u10 u28 u18 u29 (R.symmF u21); let u32 := R.transF2 (R.symm 3 14 u30) u0; let u33 := R.transF2 u30 u2; let u34 := R.transF2 (R.symm 3 14 u30) (R.symmF u10); let u35 := R.transF2 (R.symm 12 18 u31) (R.symmF u5); let u36 := R.transF1 u31 u22; let u37 := R.symm 12 6 (r4_1 hr3997 u10 u35 (R.symmF u1) u33 u11); let u38 := R.symm 17 3 (r4_2 hr4117 (R.symmF u17) (R.symmF u27) u13 (R.symmF u34) (R.symmF u20)); let u39 := r4_1 hr4048 u19 u36 (R.symmF u12) (R.symmF u28) (R.symmF u17); let u40 := R.transF2 (R.symm 6 12 u37) u13; let u41 := R.transF2 u38 u32; let u42 := R.transF2 (R.symm 9 17 u39) u41; let u43 := of_f (fun u_h => c4327 u40 u_h u42); let u44 := R.transF2 (R.symm 3 14 u30) (R.symmF u9); let u45 := of_f (fun u_h => c4229 u35 u33 u_h); let u46 := of_f (fun u_h => c4280 u34 u35 u_h); let u47 := R.transF2 (R.symm 6 12 u37) (R.symmF u4); let u48 := R.transF1 u38 u3; let u49 := R.transF1 (R.symm 6 20 u43) (R.symmF u47); let u50 := of_f (fun u_h => c4366 u44 u34 u_h); let u51 := R.transF1 u45 u3; let u52 := R.transF1 u46 u24; let u53 := of_f (fun u_h => c4274 u48 u44 u_h); let u54 := of_f (fun u_h => c4272 u51 u_h u49); let u55 := R.trans 8 13 19 u50 a0; let u56 := R.transF1 (R.symm 13 19 a0) u52; let u57 := R.transF2 u53 u14; let u58 := R.transF1 (R.symm 2 20 u54) u8; let u59 := R.transF1 (R.symm 8 19 u55) (R.symmF u57); hr4051 u15 (R.symmF u59) (R.symmF u56) (R.symmF u7) (R.symmF u58) (R.symmF u16)
  have c4373 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4014; let u2 := hm4092; let u3 := hm4102; let u4 := hm4103; let u5 := hm4125; let u6 := hm4142; let u7 := hm4159; let u8 := hm4163; let u9 := hm4185; let u10 := hm4188; let u11 := hm4204; let u12 := hm4208; let u13 := of_t (fun u_h => c4372 u_h a0); let u14 := R.transF1 a0 u0; let u15 := R.transF1 (R.symm 18 20 a0) u2; let u16 := R.symm 19 5 (r4_2 hr4001 u6 (R.symmF u13) (R.symmF u12) (R.symmF u15) (R.symmF u1)); let u17 := R.transF1 (R.symm 5 19 u16) (R.symmF u11); let u18 := r4_2 hr4010 u4 u17 u7 u14 (R.symmF u9); let u19 := R.symm 12 9 (r4_1 hr4044 u5 u17 (R.symmF u3) u13 u8); R.transC u19 u18 u10
  have c4374 : R.eq 12 19 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4102; let u1 := hm4103; let u2 := hm4125; let u3 := hm4159; let u4 := hm4163; let u5 := hm4185; let u6 := hm4188; let u7 := r4_2 hr4010 u1 a0 u3 a2 (R.symmF u5); let u8 := R.symm 12 9 (r4_1 hr4044 u2 a0 (R.symmF u0) a1 u4); R.transC u8 u7 u6
  have c4375 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4014; let u2 := hm4142; let u3 := hm4185; let u4 := hm4204; let u5 := hm4208; let u6 := of_f (fun u_h => c4374 u_h a0 a1); let u7 := R.transF2 (R.symm 12 19 u6) (R.symmF u3); let u8 := R.transF1 (R.symm 12 19 u6) u4; let u9 := of_f (fun u_h => c4293 u_h u7 a1); let u10 := R.symm 20 5 (r4_4 hr4001 u2 (R.symmF a0) (R.symmF u8) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u9) u10 u0
  have c4376 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3998; let u1 := hm4005; let u2 := hm4017; let u3 := hm4060; let u4 := hm4075; let u5 := hm4103; let u6 := hm4107; let u7 := hm4120; let u8 := hm4125; let u9 := hm4151; let u10 := hm4159; let u11 := hm4163; let u12 := hm4175; let u13 := hm4185; let u14 := hm4194; let u15 := hm4208; let u16 := of_t (fun u_h => c4373 u_h); let u17 := of_f (fun u_h => c4375 u_h a0); let u18 := R.transF1 (R.symm 13 19 u17) u12; let u19 := R.transF2 (R.symm 13 19 u17) (R.symmF u7); let u20 := R.transF1 (R.symm 13 19 u17) u8; let u21 := R.symm 14 3 (r4_2 hr4052 u10 a0 (R.symmF u13) (R.symmF u18) (R.symmF u4)); let u22 := r4_2 hr4010 u5 u20 u10 a0 (R.symmF u13); let u23 := R.transF2 (R.symm 3 14 u21) u0; let u24 := R.transF2 u21 u2; let u25 := R.transF2 (R.symm 3 14 u21) (R.symmF u5); let u26 := R.transF2 (R.symm 12 18 u22) u16; let u27 := R.transF2 (R.symm 12 18 u22) (R.symmF u3); let u28 := R.symm 12 6 (r4_1 hr3997 u5 u27 (R.symmF u1) u24 u6); let u29 := R.transF1 (R.symm 6 12 u28) (R.symmF u14); let u30 := R.symm 17 3 (r4_2 hr4117 (R.symmF u9) (R.symmF u19) u8 (R.symmF u25) (R.symmF u12)); let u31 := R.transF2 (R.symm 6 12 u28) u26; let u32 := R.transF2 (R.symm 6 12 u28) u8; let u33 := r4_1 hr4048 u11 u29 (R.symmF u7) (R.symmF u20) (R.symmF u9); let u34 := R.transF2 u30 u23; let u35 := of_f (fun u_h => c4327 u32 u31 u_h); R.transC (R.symm 9 17 u33) u35 u34
  exact let u0 := hm4005; let u1 := hm4017; let u2 := hm4055; let u3 := hm4060; let u4 := hm4071; let u5 := hm4075; let u6 := hm4077; let u7 := hm4087; let u8 := hm4103; let u9 := hm4107; let u10 := hm4113; let u11 := hm4118; let u12 := hm4128; let u13 := hm4188; let u14 := hm4194; let u15 := of_f (fun u_h => c4376 u_h); let u16 := R.transF1 u15 u5; let u17 := R.transF2 (R.symm 14 18 u15) (R.symmF u3); let u18 := R.transF1 (R.symm 14 18 u15) u8; let u19 := R.transF1 (R.symm 14 18 u15) u7; let u20 := of_f (fun u_h => c4232 u16 u_h u17); let u21 := of_f (fun u_h => c4242 u19 u_h u18); let u22 := R.transF2 (R.symm 3 20 u20) (R.symmF u6); let u23 := R.transF1 (R.symm 9 12 u21) u14; let u24 := R.transF1 (R.symm 9 12 u21) u4; let u25 := of_f (fun u_h => c4255 u22 u_h u24); let u26 := r4_2 hr3997 u8 (R.symmF u23) (R.symmF u0) u17 u9; R.transC u25 u26 u1

theorem bad24_87 : ¬ PathGood 2 4 (codeToTourney 7 528981) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 528981 c
  have hm4027 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4051 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4188 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4037 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4081 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4040 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4150 : R.eq 6 19 = false := hm2_of hnomono 0 4 6 rfl
  have hm4163 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm3999 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4080 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4103 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4083 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4099 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4199 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4084 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4118 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4033 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4173 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4205 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4063 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4123 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4011 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4122 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4160 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4185 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4204 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4095 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4141 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4164 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4028 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm4126 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4129 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm4187 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr4047 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4079 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4087 : R.eq 2 1 = false → R.eq 2 6 = false → R.eq 2 19 = false → R.eq 1 6 = false → R.eq 1 19 = false → R.eq 6 19 = false → False := hr4_of hnorain 1 2 0 4 6 rfl
  have hr4097 : R.eq 20 10 = false → R.eq 20 0 = false → R.eq 20 2 = false → R.eq 10 0 = false → R.eq 10 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 6 5 0 1 2 rfl
  have hr4130 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4156 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 3 4 1 2 rfl
  have hr4168 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 6 = false → R.eq 13 3 = false → R.eq 13 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 6 5 3 0 4 rfl
  have hr4210 : R.eq 18 3 = false → R.eq 18 6 = false → R.eq 18 8 = false → R.eq 3 6 = false → R.eq 3 8 = false → R.eq 6 8 = false → False := hr4_of hnorain 6 3 0 4 2 rfl
  have hr4049 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4008 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr4004 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 14 = false → R.eq 12 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 2 5 4 6 rfl
  have hr4000 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4044 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have hr4023 : R.eq 18 5 = false → R.eq 18 1 = false → R.eq 18 0 = false → R.eq 5 1 = false → R.eq 5 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 3 2 0 1 rfl
  have c4235 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4051; let u2 := hm4188; hr4047 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4251 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4037; let u2 := hm4081; hr4079 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4254 : R.eq 1 19 = false → R.eq 2 6 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4040; let u1 := hm4150; let u2 := hm4163; hr4087 (R.symmF u2) a1 a2 u0 a0 u1
  have c4260 : R.eq 0 20 = false → R.eq 2 10 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4080; let u2 := hm4103; hr4097 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4279 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4083; let u1 := hm4099; let u2 := hm4199; hr4130 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4302 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4084; let u1 := hm4118; let u2 := hm4188; hr4156 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4311 : R.eq 3 20 = false → R.eq 6 13 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4173; let u2 := hm4205; hr4168 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4343 : R.eq 3 8 = false → R.eq 6 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4063; let u2 := hm4123; hr4210 (R.symmF u1) (R.symmF a1) (R.symmF a2) u0 a0 u2
  have c4357 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4011; let u2 := hm4040; let u3 := hm4051; let u4 := hm4063; let u5 := hm4081; let u6 := hm4099; let u7 := hm4122; let u8 := hm4150; let u9 := hm4160; let u10 := hm4173; let u11 := hm4185; let u12 := hm4199; let u13 := hm4204; let u14 := hm4205; let u15 := R.transF1 (R.symm 13 19 a0) u10; let u16 := R.transF1 a0 u8; let u17 := R.transF1 (R.symm 13 19 a0) u7; let u18 := R.transF1 a1 u0; let u19 := R.symm 14 3 (r4_2 hr4049 u9 u18 (R.symmF u11) (R.symmF u15) (R.symmF u4)); let u20 := r4_2 hr4008 u6 u17 u9 u18 (R.symmF u11); let u21 := R.transF2 (R.symm 3 14 u19) u0; let u22 := R.transF1 (R.symm 12 18 u20) u3; let u23 := of_f (fun u_h => c4311 u21 u16 u_h); let u24 := R.transF1 (R.symm 13 19 a0) u1; let u25 := r4_1 hr4004 u12 u24 u6 u17 u9; let u26 := R.transF1 (R.symm 18 20 a1) u22; let u27 := R.transF1 (R.symm 6 20 u23) u2; let u28 := R.transF1 (R.symm 5 14 u25) u13; c4251 u28 u27 u26
  have c4358 : R.eq 18 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4011; let u2 := hm4083; let u3 := hm4095; let u4 := hm4099; let u5 := hm4122; let u6 := hm4141; let u7 := hm4160; let u8 := hm4164; let u9 := hm4185; let u10 := hm4188; let u11 := hm4199; let u12 := hm4205; let u13 := of_t (fun u_h => c4357 u_h a0); let u14 := R.transF1 a0 u0; let u15 := R.transF1 (R.symm 18 20 a0) u2; let u16 := R.symm 19 5 (r4_2 hr4000 u6 (R.symmF u13) (R.symmF u12) (R.symmF u15) (R.symmF u1)); let u17 := R.transF1 (R.symm 5 19 u16) (R.symmF u11); let u18 := r4_2 hr4008 u4 u17 u7 u14 (R.symmF u9); let u19 := R.symm 12 9 (r4_1 hr4044 u5 u17 (R.symmF u3) u13 u8); R.transC u19 u18 u10
  have c4359 : R.eq 12 19 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4095; let u1 := hm4099; let u2 := hm4122; let u3 := hm4160; let u4 := hm4164; let u5 := hm4185; let u6 := hm4188; let u7 := r4_2 hr4008 u1 a0 u3 a2 (R.symmF u5); let u8 := R.symm 12 9 (r4_1 hr4044 u2 a0 (R.symmF u0) a1 u4); R.transC u8 u7 u6
  have c4360 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4011; let u2 := hm4141; let u3 := hm4185; let u4 := hm4199; let u5 := hm4205; let u6 := of_f (fun u_h => c4359 u_h a0 a1); let u7 := R.transF2 (R.symm 12 19 u6) (R.symmF u3); let u8 := R.transF1 (R.symm 12 19 u6) u4; let u9 := of_f (fun u_h => c4279 u_h u7 a1); let u10 := R.symm 20 5 (r4_4 hr4000 u2 (R.symmF a0) (R.symmF u8) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u9) u10 u0
  have c4361 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3998; let u1 := hm4051; let u2 := hm4063; let u3 := hm4081; let u4 := hm4099; let u5 := hm4122; let u6 := hm4150; let u7 := hm4160; let u8 := hm4173; let u9 := hm4185; let u10 := hm4205; let u11 := of_t (fun u_h => c4358 u_h); let u12 := of_f (fun u_h => c4360 u_h a0); let u13 := R.transF1 (R.symm 13 19 u12) u8; let u14 := R.transF1 u12 u6; let u15 := R.transF1 (R.symm 13 19 u12) u5; let u16 := R.symm 14 3 (r4_2 hr4049 u7 a0 (R.symmF u9) (R.symmF u13) (R.symmF u2)); let u17 := r4_2 hr4008 u4 u15 u7 a0 (R.symmF u9); let u18 := R.transF2 (R.symm 3 14 u16) u0; let u19 := R.transF2 (R.symm 3 14 u16) (R.symmF u3); let u20 := R.transF1 (R.symm 12 18 u17) u1; let u21 := of_f (fun u_h => c4311 u18 u14 u_h); let u22 := of_f (fun u_h => c4343 u19 u_h u20); R.transC (R.symm 6 18 u22) u21 u11
  exact let u0 := hm4028; let u1 := hm4051; let u2 := hm4080; let u3 := hm4081; let u4 := hm4083; let u5 := hm4099; let u6 := hm4103; let u7 := hm4126; let u8 := hm4129; let u9 := hm4141; let u10 := hm4150; let u11 := hm4160; let u12 := hm4163; let u13 := hm4164; let u14 := hm4185; let u15 := hm4187; let u16 := hm4188; let u17 := hm4199; let u18 := hm4204; let u19 := of_t (fun u_h => c4358 u_h); let u20 := of_f (fun u_h => c4361 u_h); let u21 := R.transF1 (R.symm 14 18 u20) u5; let u22 := R.transF1 (R.symm 14 18 u20) u3; let u23 := R.transF1 u20 u4; let u24 := R.transF1 (R.symm 14 18 u20) u15; let u25 := of_f (fun u_h => c4235 u22 u_h u21); let u26 := R.transF2 u25 u13; let u27 := R.transF1 u25 u8; let u28 := r4_2 hr4004 u17 u23 u5 u26 u11; let u29 := of_f (fun u_h => c4302 u27 u_h u24); let u30 := R.transF2 (R.symm 5 19 u28) u9; let u31 := R.transF1 (R.symm 5 19 u28) u18; let u32 := R.transF1 (R.symm 2 18 u29) u2; let u33 := R.transF1 (R.symm 2 18 u29) u12; let u34 := R.transF2 (R.symm 2 18 u29) u19; let u35 := R.transF2 (R.symm 2 18 u29) u14; let u36 := of_f (fun u_h => c4254 u31 u_h u35); let u37 := R.symm 5 0 (r4_4 hr4023 (R.symmF u4) (R.symmF u33) (R.symmF u32) (R.symmF u18) (R.symmF u7)); let u38 := R.transF2 (R.symm 2 6 u36) u0; let u39 := R.transF2 (R.symm 0 5 u37) u30; c4260 u39 u38 u34

theorem bad24_88 : ¬ PathGood 2 4 (codeToTourney 7 529037) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 529037 c
  have hm4019 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4054 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4156 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4001 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4011 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4208 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4026 : R.eq 7 19 = false := hm2_of hnomono 1 4 6 rfl
  have hm4058 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4136 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4018 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4199 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4200 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4036 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4060 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4098 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm4021 : R.eq 3 15 = false := R.symmF (hm2_of hnomono 6 0 3 rfl)
  have hm4042 : R.eq 15 19 = false := R.symmF (hm2_of hnomono 4 6 0 rfl)
  have hm4153 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4012 : R.eq 0 7 = false := hm2_of hnomono 0 1 4 rfl
  have hm4126 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4002 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4117 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4097 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4112 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4197 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4142 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4046 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4182 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4043 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4095 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4124 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4131 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4164 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4190 : R.eq 0 15 = false := R.symmF (hm2_of hnomono 6 0 1 rfl)
  have hm4203 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4157 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4096 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm3995 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm4180 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4187 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4114 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hr4041 : R.eq 18 4 = false → R.eq 18 2 = false → R.eq 18 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 3 1 2 0 rfl
  have hr4057 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 5 4 0 1 rfl
  have hr4073 : R.eq 4 7 = false → R.eq 4 19 = false → R.eq 4 20 = false → R.eq 7 19 = false → R.eq 7 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 3 1 4 6 5 rfl
  have hr4093 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 5 3 2 0 rfl
  have hr4102 : R.eq 3 9 = false → R.eq 3 8 = false → R.eq 3 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 0 3 4 2 5 rfl
  have hr4107 : R.eq 14 19 = false → R.eq 14 15 = false → R.eq 14 3 = false → R.eq 19 15 = false → R.eq 19 3 = false → R.eq 15 3 = false → False := hr4_of hnorain 5 4 6 0 3 rfl
  have hr4125 : R.eq 1 0 = false → R.eq 1 7 = false → R.eq 1 19 = false → R.eq 0 7 = false → R.eq 0 19 = false → R.eq 7 19 = false → False := hr4_of hnorain 2 0 1 4 6 rfl
  have hr4128 : R.eq 19 20 = false → R.eq 19 10 = false → R.eq 19 3 = false → R.eq 20 10 = false → R.eq 20 3 = false → R.eq 10 3 = false → False := hr4_of hnorain 4 6 5 0 3 rfl
  have hr4133 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4162 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4169 : R.eq 0 7 = false → R.eq 0 19 = false → R.eq 0 20 = false → R.eq 7 19 = false → R.eq 7 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 0 1 4 6 5 rfl
  have hr4174 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 3 4 2 0 rfl
  have hr4181 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 3 = false → R.eq 14 6 = false → R.eq 14 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 6 5 4 0 3 rfl
  have hr4014 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 14 = false → R.eq 12 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 2 5 4 6 rfl
  have hr4004 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4072 : R.eq 3 9 = false → R.eq 3 19 = false → R.eq 3 20 = false → R.eq 9 19 = false → R.eq 9 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 0 3 4 6 5 rfl
  have hr4068 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 0 = false → R.eq 9 6 = false → R.eq 9 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 3 4 0 1 rfl
  have c4232 : R.eq 1 4 = false → R.eq 1 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4054; let u2 := hm4156; hr4041 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4238 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4011; let u2 := hm4208; hr4057 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4247 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4026; let u1 := hm4058; let u2 := hm4136; hr4073 u1 a0 a1 u0 a2 u2
  have c4261 : R.eq 1 13 = false → R.eq 1 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4199; let u2 := hm4200; hr4093 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4266 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4060; let u2 := hm4098; hr4102 u2 a0 a1 (R.symmF u0) a2 u1
  have c4270 : R.eq 3 14 = false → R.eq 3 19 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4042; let u2 := hm4153; hr4107 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4281 : R.eq 0 19 = false → R.eq 1 7 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4026; let u2 := hm4126; hr4125 (R.symmF u2) a1 a2 u0 a0 u1
  have c4283 : R.eq 3 19 = false → R.eq 3 20 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4117; let u2 := hm4136; hr4128 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4286 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4097; let u1 := hm4112; let u2 := hm4197; hr4133 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4309 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4142; let u2 := hm4200; hr4162 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4315 : R.eq 0 19 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4026; let u2 := hm4136; hr4169 u0 a0 a1 u1 a2 u2
  have c4320 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4046; let u2 := hm4182; hr4174 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4326 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4011; let u2 := hm4043; hr4181 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4356 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm4018; let u1 := hm4054; let u2 := hm4095; let u3 := hm4097; let u4 := hm4112; let u5 := hm4124; let u6 := hm4131; let u7 := hm4136; let u8 := hm4142; let u9 := hm4153; let u10 := hm4156; let u11 := hm4164; let u12 := hm4190; let u13 := hm4197; let u14 := hm4199; let u15 := hm4200; let u16 := hm4203; let u17 := hm4208; let u18 := R.transF1 (R.symm 18 20 a1) u3; let u19 := R.transF1 (R.symm 18 20 a1) u1; let u20 := R.transF1 (R.symm 13 19 a0) u5; let u21 := R.transF1 (R.symm 13 19 a0) u0; let u22 := R.transF1 (R.symm 13 19 a0) u8; let u23 := r4_1 hr4014 u13 u21 u4 u20 u9; let u24 := R.transF1 (R.symm 5 14 u23) u6; let u25 := of_f (fun u_h => c4247 u22 u19 u_h); let u26 := R.transF1 (R.symm 7 20 u25) u11; let u27 := of_f (fun u_h => c4326 u24 u_h u26); let u28 := R.transF2 (R.symm 3 20 u27) (R.symmF u7); let u29 := R.transF1 (R.symm 3 20 u27) u16; let u30 := of_f (fun u_h => c4270 u24 u28 u_h); let u31 := of_f (fun u_h => c4261 u_h u29 u18); let u32 := R.transF1 u30 u12; let u33 := R.transF1 (R.symm 1 13 u31) (R.symmF u10); let u34 := of_f (fun u_h => c4238 u32 u_h u26); let u35 := of_f (fun u_h => c4309 u33 u_h u19); R.transC u34 (R.symm 2 20 u35) u2
  have c4357 : R.eq 18 20 = true → False := fun a0 => let u0 := hm4001; let u1 := hm4018; let u2 := hm4043; let u3 := hm4054; let u4 := hm4095; let u5 := hm4097; let u6 := hm4098; let u7 := hm4131; let u8 := hm4136; let u9 := hm4153; let u10 := hm4156; let u11 := hm4157; let u12 := hm4182; let u13 := hm4190; let u14 := hm4199; let u15 := hm4200; let u16 := hm4203; let u17 := hm4208; let u18 := of_t (fun u_h => c4356 u_h a0); let u19 := R.transF1 (R.symm 18 20 a0) u12; let u20 := R.transF1 (R.symm 18 20 a0) u5; let u21 := R.transF1 (R.symm 18 20 a0) u3; let u22 := R.symm 19 5 (r4_2 hr4004 u8 (R.symmF u18) (R.symmF u15) (R.symmF u20) (R.symmF u1)); let u23 := R.transF1 (R.symm 5 19 u22) u7; let u24 := r4_2 hr4072 u6 u23 u11 u19 u8; let u25 := R.transF1 (R.symm 3 20 u24) u16; let u26 := R.transF1 (R.symm 3 20 u24) (R.symmF u2); let u27 := R.transF2 (R.symm 3 20 u24) (R.symmF u0); let u28 := of_f (fun u_h => c4261 u_h u25 u20); let u29 := of_f (fun u_h => c4270 u27 u23 u_h); let u30 := R.transF1 (R.symm 1 13 u28) (R.symmF u10); let u31 := R.transF1 u29 u13; let u32 := of_f (fun u_h => c4309 u30 u_h u21); let u33 := of_f (fun u_h => c4238 u31 u_h u26); R.transC u33 (R.symm 2 20 u32) u4
  have c4360 : R.eq 3 14 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4096; let u1 := hm4112; let u2 := hm4131; let u3 := hm4182; let u4 := hm4197; let u5 := R.transF2 (R.symm 3 14 a0) (R.symmF u1); let u6 := R.transF1 (R.symm 3 14 a0) (R.symmF u2); let u7 := R.transF2 (R.symm 3 14 a0) (R.symmF u0); let u8 := of_f (fun u_h => c4286 u6 u_h a1); let u9 := of_f (fun u_h => c4266 u7 u5 u_h); R.transC u9 u8 u3
  have c4361 : R.eq 3 20 = true → R.eq 3 14 = false → False := fun a0 a1 => let u0 := hm3995; let u1 := hm4043; let u2 := hm4095; let u3 := hm4131; let u4 := hm4136; let u5 := hm4153; let u6 := hm4156; let u7 := hm4190; let u8 := hm4199; let u9 := hm4200; let u10 := hm4203; let u11 := hm4208; let u12 := R.transF2 (R.symm 3 20 a0) (R.symmF u4); let u13 := R.transF1 (R.symm 3 20 a0) u10; let u14 := R.transF1 (R.symm 3 20 a0) (R.symmF u1); let u15 := R.transF1 (R.symm 3 20 a0) (R.symmF u0); let u16 := R.transF1 (R.symm 3 20 a0) (R.symmF u3); let u17 := of_f (fun u_h => c4270 a1 u12 u_h); let u18 := of_f (fun u_h => c4261 u_h u13 u16); let u19 := R.transF1 u17 u7; let u20 := R.transF1 (R.symm 1 13 u18) (R.symmF u6); let u21 := of_f (fun u_h => c4238 u19 u_h u14); let u22 := of_f (fun u_h => c4309 u20 u_h u15); R.transC u21 (R.symm 2 20 u22) u2
  have c4362 : R.eq 6 20 = true → False := fun a0 => let u0 := hm4157; let u1 := hm4164; let u2 := hm4180; let u3 := hm4182; let u4 := hm4187; let u5 := hm4208; let u6 := of_t (fun u_h => c4357 u_h); let u7 := R.transF1 (R.symm 6 20 a0) u5; let u8 := R.transF2 (R.symm 6 20 a0) (R.symmF u6); let u9 := R.transF1 (R.symm 6 20 a0) (R.symmF u1); let u10 := of_f (fun u_h => c4315 u_h u7 u9); let u11 := R.transF2 (R.symm 0 19 u10) (R.symmF u2); let u12 := R.symm 9 0 (r4_4 hr4068 (R.symmF u3) (R.symmF u8) (R.symmF u11) (R.symmF u4) (R.symmF u5)); R.transC (R.symm 0 9 u12) u10 u0
  have c4363 : R.eq 3 14 = false → False := fun a0 => let u0 := of_t (fun u_h => c4362 u_h); let u1 := of_t (fun u_h => c4361 u_h a0); c4326 a0 u1 u0
  exact let u0 := hm4001; let u1 := hm4011; let u2 := hm4054; let u3 := hm4058; let u4 := hm4095; let u5 := hm4096; let u6 := hm4114; let u7 := hm4126; let u8 := hm4136; let u9 := hm4153; let u10 := hm4156; let u11 := hm4157; let u12 := hm4182; let u13 := hm4187; let u14 := hm4203; let u15 := hm4208; let u16 := of_f (fun u_h => c4363 u_h); let u17 := of_f (fun u_h => c4360 u16 u_h); let u18 := R.transF2 (R.symm 3 14 u16) u0; let u19 := R.transF1 (R.symm 3 14 u16) u14; let u20 := R.transF2 (R.symm 3 14 u16) u9; let u21 := R.transF1 (R.symm 14 18 u17) u19; let u22 := R.transF1 (R.symm 14 18 u17) u1; let u23 := R.transF1 (R.symm 14 18 u17) u5; let u24 := of_f (fun u_h => c4283 u20 u18 u_h); let u25 := of_f (fun u_h => c4320 u_h u21 u23); let u26 := R.transF1 (R.symm 10 19 u24) u6; let u27 := R.transF1 (R.symm 1 9 u25) u7; let u28 := R.transF2 (R.symm 1 9 u25) u11; let u29 := of_f (fun u_h => c4281 u26 u_h u28); let u30 := R.symm 18 0 (r4_2 hr4068 (R.symmF u12) (R.symmF u22) (R.symmF u13) (R.symmF u27) (R.symmF u15)); let u31 := R.transF2 (R.symm 1 7 u29) (R.symmF u3); let u32 := R.transF1 (R.symm 0 18 u30) (R.symmF u4); c4232 u31 u21 u32

theorem bad24_89 : ¬ PathGood 2 4 (codeToTourney 7 594433) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 594433 c
  have hm4023 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4046 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4148 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4002 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4091 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4158 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4082 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4047 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4060 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4079 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4032 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4108 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm3994 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4177 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4039 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4129 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4146 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4087 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4107 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4130 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4009 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4116 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4162 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4022 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4059 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4109 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4122 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4125 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4136 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4161 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4184 : R.eq 0 16 = false := hm2_of hnomono 0 1 6 rfl
  have hm4073 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4083 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4105 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4147 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4152 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hr4038 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4112 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 6 = false → R.eq 12 14 = false → R.eq 12 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 2 5 4 0 rfl
  have hr4113 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4117 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 16 = false → R.eq 8 2 = false → R.eq 8 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 5 4 2 1 6 rfl
  have hr4124 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 4 2 0 1 rfl
  have hr4126 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 1 6 5 4 0 rfl
  have hr4127 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4007 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr4034 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have hr3999 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4004 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 14 = false → R.eq 12 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 2 5 4 6 rfl
  have hr4044 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4049 : R.eq 12 14 = false → R.eq 12 7 = false → R.eq 12 16 = false → R.eq 14 7 = false → R.eq 14 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 2 5 4 1 6 rfl
  have c4193 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4046; let u2 := hm4148; hr4038 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4231 : R.eq 5 6 = false → R.eq 6 12 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4091; let u2 := hm4158; hr4112 u2 a2 a0 u1 (R.symmF a1) (R.symmF u0)
  have c4232 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4082; let u1 := hm4091; let u2 := hm4158; hr4113 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4235 : R.eq 2 14 = false → R.eq 8 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4060; let u2 := hm4079; hr4117 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c4240 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4079; let u2 := hm4108; hr4124 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4241 : R.eq 6 16 = false → R.eq 6 20 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4002; let u2 := hm4177; hr4126 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4242 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4129; let u2 := hm4146; hr4127 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4288 : R.eq 12 19 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4087; let u1 := hm4091; let u2 := hm4107; let u3 := hm4129; let u4 := hm4130; let u5 := hm4146; let u6 := hm4148; let u7 := r4_2 hr4007 u1 a0 u3 a2 (R.symmF u5); let u8 := R.symm 12 9 (r4_1 hr4034 u2 a0 (R.symmF u0) a1 u4); R.transC u8 u7 u6
  have c4289 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3994; let u1 := hm4009; let u2 := hm4116; let u3 := hm4146; let u4 := hm4158; let u5 := hm4162; let u6 := of_f (fun u_h => c4288 u_h a0 a1); let u7 := R.transF2 (R.symm 12 19 u6) (R.symmF u3); let u8 := R.transF1 (R.symm 12 19 u6) u4; let u9 := of_f (fun u_h => c4232 u_h u7 a1); let u10 := R.symm 20 5 (r4_4 hr3999 u2 (R.symmF a0) (R.symmF u8) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u9) u10 u0
  have c4290 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4009; let u1 := hm4022; let u2 := hm4059; let u3 := hm4091; let u4 := hm4107; let u5 := hm4109; let u6 := hm4122; let u7 := hm4125; let u8 := hm4129; let u9 := hm4136; let u10 := hm4146; let u11 := hm4158; let u12 := hm4161; let u13 := hm4184; let u14 := of_f (fun u_h => c4289 u_h a0); let u15 := R.transF1 (R.symm 13 19 u14) u9; let u16 := R.transF1 (R.symm 13 19 u14) u6; let u17 := R.transF1 (R.symm 13 19 u14) u4; let u18 := R.transF1 (R.symm 13 19 u14) u0; let u19 := r4_1 hr4004 u11 u18 u3 u17 u8; let u20 := R.symm 14 3 (r4_2 hr4044 u8 a0 (R.symmF u10) (R.symmF u15) (R.symmF u2)); let u21 := of_f (fun u_h => c4242 u_h u16 a0); let u22 := R.transF1 (R.symm 5 14 u19) u12; let u23 := R.transF1 (R.symm 5 14 u19) u7; let u24 := R.transF1 (R.symm 3 14 u20) u5; let u25 := R.transF2 u21 u1; let u26 := of_f (fun u_h => c4235 u23 u_h u25); let u27 := of_f (fun u_h => c4240 u_h u24 u22); R.transC u27 u26 u13
  exact let u0 := hm4046; let u1 := hm4073; let u2 := hm4079; let u3 := hm4082; let u4 := hm4083; let u5 := hm4091; let u6 := hm4105; let u7 := hm4116; let u8 := hm4129; let u9 := hm4130; let u10 := hm4147; let u11 := hm4148; let u12 := hm4152; let u13 := hm4158; let u14 := hm4177; let u15 := of_f (fun u_h => c4290 u_h); let u16 := R.transF1 (R.symm 14 18 u15) u5; let u17 := R.transF1 (R.symm 14 18 u15) u2; let u18 := R.transF1 u15 u3; let u19 := R.transF2 (R.symm 14 18 u15) (R.symmF u4); let u20 := of_f (fun u_h => c4193 u17 u_h u16); let u21 := R.transF2 u20 u9; let u22 := R.transF1 (R.symm 9 12 u20) u12; let u23 := R.transF1 (R.symm 9 12 u20) u6; let u24 := r4_2 hr4004 u13 u18 u5 u21 u8; let u25 := of_f (fun u_h => c4231 u_h u22 u18); let u26 := r4_2 hr4049 u5 (R.symmF u23) (R.symmF u10) u19 u1; let u27 := R.transF2 (R.symm 5 19 u24) u7; let u28 := R.transF2 u25 u27; let u29 := R.transF1 (R.symm 12 16 u26) u22; c4241 u29 u28 u19

theorem bad24_90 : ¬ PathGood 2 4 (codeToTourney 7 594434) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 594434 c
  have hm4025 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4050 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4171 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4038 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4177 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4087 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4096 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4183 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4044 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4147 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4168 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4083 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4140 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4002 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4024 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4069 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4080 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4088 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4116 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4117 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4136 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4153 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4156 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4167 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm4169 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4190 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4093 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4150 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm3994 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4008 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4129 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4188 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4001 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4084 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4112 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4149 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hr4043 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4110 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 1 = false → R.eq 9 6 = false → R.eq 9 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 3 4 0 2 rfl
  have hr4122 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4144 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4181 : R.eq 18 5 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 3 2 1 0 rfl
  have hr4006 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr4049 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 5 4 6 3 0 rfl
  have hr4054 : R.eq 12 14 = false → R.eq 12 7 = false → R.eq 12 16 = false → R.eq 14 7 = false → R.eq 14 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 2 5 4 1 6 rfl
  have hr4011 : R.eq 0 1 = false → R.eq 0 12 = false → R.eq 0 14 = false → R.eq 1 12 = false → R.eq 1 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 1 0 2 5 4 rfl
  have hr4040 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have hr3999 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4032 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 7 = false → R.eq 12 14 = false → R.eq 12 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 2 5 4 1 rfl
  have c4209 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4050; let u2 := hm4171; hr4043 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4245 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4171; let u2 := hm4177; hr4110 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4253 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4087; let u1 := hm4096; let u2 := hm4183; hr4122 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4270 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4044; let u1 := hm4147; let u2 := hm4168; hr4144 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4296 : R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4083; let u1 := hm4087; let u2 := hm4140; hr4181 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4315 : R.eq 13 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4002; let u1 := hm4024; let u2 := hm4069; let u3 := hm4080; let u4 := hm4088; let u5 := hm4096; let u6 := hm4116; let u7 := hm4117; let u8 := hm4136; let u9 := hm4147; let u10 := hm4153; let u11 := hm4156; let u12 := hm4167; let u13 := hm4168; let u14 := hm4169; let u15 := hm4190; let u16 := R.transF1 (R.symm 13 19 a0) u11; let u17 := R.transF1 (R.symm 13 19 a0) u8; let u18 := R.transF1 (R.symm 13 19 a0) u6; let u19 := r4_2 hr4006 u5 u18 u9 a1 (R.symmF u13); let u20 := R.symm 14 3 (r4_2 hr4049 u9 a1 (R.symmF u13) (R.symmF u16) (R.symmF u2)); let u21 := of_f (fun u_h => c4270 u_h u17 a1); let u22 := R.transF2 (R.symm 12 18 u19) (R.symmF u4); let u23 := R.transF1 (R.symm 3 14 u20) u15; let u24 := R.transF1 (R.symm 4 14 u21) u10; let u25 := R.transF2 u21 u1; let u26 := R.symm 12 7 (r4_1 hr4054 u5 u22 (R.symmF u14) u25 u3); let u27 := r4_1 hr4011 u7 u24 u12 u23 u5; R.transC u27 (R.symm 7 12 u26) u0
  have c4317 : R.eq 12 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4093; let u1 := hm4096; let u2 := hm4116; let u3 := hm4147; let u4 := hm4150; let u5 := hm4168; let u6 := hm4171; let u7 := of_t (fun u_h => c4315 u_h a1); let u8 := R.symm 12 9 (r4_1 hr4040 u2 a0 (R.symmF u0) u7 u4); let u9 := r4_2 hr4006 u1 a0 u3 a1 (R.symmF u5); R.transC u8 u9 u6
  have c4318 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3994; let u1 := hm4008; let u2 := hm4129; let u3 := hm4168; let u4 := hm4183; let u5 := hm4188; let u6 := of_t (fun u_h => c4315 u_h a0); let u7 := of_f (fun u_h => c4317 u_h a0); let u8 := R.transF2 (R.symm 12 19 u7) (R.symmF u3); let u9 := R.transF1 (R.symm 12 19 u7) u4; let u10 := of_f (fun u_h => c4253 u_h u8 a0); let u11 := R.symm 20 5 (r4_4 hr3999 u2 (R.symmF u6) (R.symmF u9) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u10) u11 u0
  exact let u0 := hm4001; let u1 := hm4002; let u2 := hm4050; let u3 := hm4084; let u4 := hm4087; let u5 := hm4096; let u6 := hm4112; let u7 := hm4117; let u8 := hm4149; let u9 := hm4167; let u10 := hm4169; let u11 := hm4171; let u12 := hm4177; let u13 := hm4183; let u14 := of_f (fun u_h => c4318 u_h); let u15 := R.transF1 (R.symm 14 18 u14) u0; let u16 := R.transF1 (R.symm 14 18 u14) u5; let u17 := R.transF1 (R.symm 14 18 u14) u3; let u18 := R.transF1 u14 u4; let u19 := of_f (fun u_h => c4209 u17 u_h u16); let u20 := R.transF1 u19 u9; let u21 := R.transF1 (R.symm 9 12 u19) u6; let u22 := of_f (fun u_h => c4245 u20 u_h u15); let u23 := r4_2 hr4032 u13 u18 u5 (R.symmF u21) (R.symmF u10); let u24 := R.transF1 (R.symm 1 18 u22) u7; let u25 := R.transF1 (R.symm 1 18 u22) (R.symmF u8); let u26 := R.transF1 u23 u1; c4296 u26 u24 u25

theorem bad24_91 : ¬ PathGood 2 4 (codeToTourney 7 594440) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 594440 c
  have hm4033 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4055 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4185 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4034 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4091 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4132 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4073 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4099 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4096 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4112 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4202 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm3996 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm4117 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4220 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4044 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4110 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4128 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4151 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4032 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4218 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4019 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4039 : R.eq 16 17 = false := hm2_of hnomono 1 6 2 rfl
  have hm4051 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4097 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm4125 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4159 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4164 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4182 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4208 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4160 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4015 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4144 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4206 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm3999 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4086 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4092 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4124 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4183 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr4050 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4111 : R.eq 17 2 = false → R.eq 17 0 = false → R.eq 17 3 = false → R.eq 2 0 = false → R.eq 2 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 6 2 1 0 3 rfl
  have hr4120 : R.eq 2 16 = false → R.eq 2 18 = false → R.eq 2 9 = false → R.eq 16 18 = false → R.eq 16 9 = false → R.eq 18 9 = false → False := hr4_of hnorain 2 1 6 3 4 rfl
  have hr4138 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4169 : R.eq 12 10 = false → R.eq 12 3 = false → R.eq 12 4 = false → R.eq 10 3 = false → R.eq 10 4 = false → R.eq 3 4 = false → False := hr4_of hnorain 2 5 0 3 1 rfl
  have hr4172 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 3 4 2 0 rfl
  have hr4177 : R.eq 17 12 = false → R.eq 17 13 = false → R.eq 17 9 = false → R.eq 12 13 = false → R.eq 12 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 6 2 5 3 4 rfl
  have hr4214 : R.eq 4 16 = false → R.eq 4 20 = false → R.eq 4 14 = false → R.eq 16 20 = false → R.eq 16 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 3 1 6 5 4 rfl
  have hr4014 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr4002 : R.eq 4 16 = false → R.eq 4 17 = false → R.eq 4 12 = false → R.eq 16 17 = false → R.eq 16 12 = false → R.eq 17 12 = false → False := hr4_of hnorain 3 1 6 2 5 rfl
  have hr4046 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have hr4003 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4061 : R.eq 12 14 = false → R.eq 12 7 = false → R.eq 12 16 = false → R.eq 14 7 = false → R.eq 14 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 2 5 4 1 6 rfl
  have c4233 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4055; let u2 := hm4185; hr4050 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4267 : R.eq 0 17 = false → R.eq 2 3 = false → R.eq 3 17 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4091; let u2 := hm4132; hr4111 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c4273 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4073; let u1 := hm4099; let u2 := hm4185; hr4120 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c4285 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4096; let u1 := hm4112; let u2 := hm4202; hr4138 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4308 : R.eq 3 12 = false → R.eq 4 10 = false → R.eq 4 12 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4117; let u2 := hm4220; hr4169 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4311 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4044; let u2 := hm4185; hr4172 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4316 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4110; let u1 := hm4128; let u2 := hm4151; hr4177 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c4345 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4032; let u2 := hm4218; hr4214 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4354 : R.eq 13 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4019; let u1 := hm4032; let u2 := hm4034; let u3 := hm4039; let u4 := hm4051; let u5 := hm4055; let u6 := hm4097; let u7 := hm4099; let u8 := hm4112; let u9 := hm4125; let u10 := hm4128; let u11 := hm4132; let u12 := hm4151; let u13 := hm4159; let u14 := hm4164; let u15 := hm4182; let u16 := hm4185; let u17 := hm4208; let u18 := R.transF2 (R.symm 13 19 a0) (R.symmF u9); let u19 := R.transF1 (R.symm 13 19 a0) u10; let u20 := r4_2 hr4014 u8 u19 u13 a1 (R.symmF u15); let u21 := R.transF1 u20 u16; let u22 := of_f (fun u_h => c4316 u21 u_h u18); let u23 := R.transF1 (R.symm 12 18 u20) u5; let u24 := R.transF1 u20 u4; let u25 := R.transF2 (R.symm 12 18 u20) (R.symmF u7); let u26 := R.transF1 u22 u0; let u27 := R.transF1 (R.symm 9 17 u22) u6; let u28 := R.transF1 u22 u2; let u29 := R.transF2 (R.symm 9 17 u22) (R.symmF u3); let u30 := r4_1 hr4002 u1 u24 u3 (R.symmF u25) (R.symmF u12); let u31 := of_f (fun u_h => c4311 u26 u_h u23); let u32 := of_f (fun u_h => c4273 u28 u_h u29); let u33 := R.transF1 (R.symm 4 17 u30) u14; let u34 := R.transF1 (R.symm 1 18 u31) (R.symmF u17); let u35 := R.transF2 (R.symm 2 18 u32) (R.symmF u34); c4267 u33 u35 u27
  have c4356 : R.eq 12 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4110; let u1 := hm4112; let u2 := hm4128; let u3 := hm4159; let u4 := hm4160; let u5 := hm4182; let u6 := hm4185; let u7 := of_t (fun u_h => c4354 u_h a1); let u8 := R.symm 12 9 (r4_1 hr4046 u2 a0 (R.symmF u0) u7 u4); let u9 := r4_2 hr4014 u1 a0 u3 a1 (R.symmF u5); R.transC u8 u9 u6
  have c4357 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3998; let u1 := hm4015; let u2 := hm4144; let u3 := hm4182; let u4 := hm4202; let u5 := hm4206; let u6 := of_t (fun u_h => c4354 u_h a0); let u7 := of_f (fun u_h => c4356 u_h a0); let u8 := R.transF2 (R.symm 12 19 u7) (R.symmF u3); let u9 := R.transF1 (R.symm 12 19 u7) u4; let u10 := of_f (fun u_h => c4285 u_h u8 a0); let u11 := R.symm 20 5 (r4_4 hr4003 u2 (R.symmF u6) (R.symmF u9) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u10) u11 u0
  exact let u0 := hm3999; let u1 := hm4032; let u2 := hm4051; let u3 := hm4055; let u4 := hm4086; let u5 := hm4092; let u6 := hm4097; let u7 := hm4099; let u8 := hm4112; let u9 := hm4124; let u10 := hm4183; let u11 := hm4185; let u12 := hm4218; let u13 := hm4220; let u14 := of_f (fun u_h => c4357 u_h); let u15 := R.transF1 (R.symm 14 18 u14) u8; let u16 := R.transF1 (R.symm 14 18 u14) u5; let u17 := R.transF1 u14 u2; let u18 := R.transF2 (R.symm 14 18 u14) (R.symmF u7); let u19 := of_f (fun u_h => c4233 u16 u_h u15); let u20 := of_f (fun u_h => c4345 u17 u_h u18); let u21 := R.transF1 (R.symm 9 12 u19) u6; let u22 := R.transF1 (R.symm 9 12 u19) u9; let u23 := R.transF2 (R.symm 4 20 u20) (R.symmF u0); let u24 := r4_2 hr4061 u8 (R.symmF u22) (R.symmF u10) u18 u4; let u25 := of_f (fun u_h => c4308 u21 u23 u_h); R.transC u25 u24 u1

theorem bad24_92 : ¬ PathGood 2 4 (codeToTourney 7 594442) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 594442 c
  have hm4034 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4061 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4209 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4008 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4146 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4207 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4104 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4119 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4225 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4062 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4083 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4100 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4057 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4180 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4205 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm3995 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm4127 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4243 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4023 : R.eq 1 15 = false := R.symmF (hm2_of hnomono 6 0 2 rfl)
  have hm4045 : R.eq 15 16 = false := R.symmF (hm2_of hnomono 1 6 0 rfl)
  have hm4096 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4033 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4240 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4115 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4141 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4183 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4013 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4160 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4230 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4015 : R.eq 3 15 = false := R.symmF (hm2_of hnomono 6 0 3 rfl)
  have hm4099 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4107 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4145 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4167 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4173 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4186 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4204 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm3998 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4105 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm4136 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hr4056 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4066 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 3 = false → R.eq 7 0 = false → R.eq 7 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 5 4 1 0 3 rfl
  have hr4153 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4163 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 16 = false → R.eq 8 2 = false → R.eq 8 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 5 4 2 1 6 rfl
  have hr4178 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 19 18 = false → R.eq 19 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 4 6 3 1 rfl
  have hr4191 : R.eq 12 10 = false → R.eq 12 3 = false → R.eq 12 4 = false → R.eq 10 3 = false → R.eq 10 4 = false → R.eq 3 4 = false → False := hr4_of hnorain 2 5 0 3 1 rfl
  have hr4232 : R.eq 7 16 = false → R.eq 7 15 = false → R.eq 7 1 = false → R.eq 16 15 = false → R.eq 16 1 = false → R.eq 15 1 = false → False := hr4_of hnorain 4 1 6 0 2 rfl
  have hr4237 : R.eq 4 16 = false → R.eq 4 20 = false → R.eq 4 14 = false → R.eq 16 20 = false → R.eq 16 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 3 1 6 5 4 rfl
  have hr4012 : R.eq 12 14 = false → R.eq 12 19 = false → R.eq 12 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 2 5 4 6 3 rfl
  have hr4052 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have hr4002 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4009 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 14 = false → R.eq 12 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 2 5 4 6 rfl
  have hr4067 : R.eq 12 14 = false → R.eq 12 7 = false → R.eq 12 16 = false → R.eq 14 7 = false → R.eq 14 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 2 5 4 1 6 rfl
  have hr4053 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 4 2 1 0 rfl
  have c4257 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4061; let u2 := hm4209; hr4056 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4259 : R.eq 0 14 = false → R.eq 3 7 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4146; let u2 := hm4207; hr4066 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4316 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4104; let u1 := hm4119; let u2 := hm4225; hr4153 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4325 : R.eq 2 14 = false → R.eq 8 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4062; let u1 := hm4083; let u2 := hm4100; hr4163 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c4336 : R.eq 4 14 = false → R.eq 4 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4057; let u1 := hm4180; let u2 := hm4205; hr4178 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4345 : R.eq 3 12 = false → R.eq 4 10 = false → R.eq 4 12 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4127; let u2 := hm4243; hr4191 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4378 : R.eq 1 7 = false → R.eq 1 16 = false → R.eq 7 15 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4045; let u2 := hm4096; hr4232 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4383 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4033; let u2 := hm4240; hr4237 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4393 : R.eq 12 19 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4115; let u1 := hm4119; let u2 := hm4141; let u3 := hm4180; let u4 := hm4183; let u5 := hm4205; let u6 := hm4209; let u7 := r4_2 hr4012 u1 a0 u3 a2 (R.symmF u5); let u8 := R.symm 12 9 (r4_1 hr4052 u2 a0 (R.symmF u0) a1 u4); R.transC u8 u7 u6
  have c4394 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4013; let u2 := hm4160; let u3 := hm4205; let u4 := hm4225; let u5 := hm4230; let u6 := of_f (fun u_h => c4393 u_h a0 a1); let u7 := R.transF2 (R.symm 12 19 u6) (R.symmF u3); let u8 := R.transF1 (R.symm 12 19 u6) u4; let u9 := of_f (fun u_h => c4316 u_h u7 a1); let u10 := R.symm 20 5 (r4_4 hr4002 u2 (R.symmF a0) (R.symmF u8) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u9) u10 u0
  have c4395 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3995; let u1 := hm4013; let u2 := hm4015; let u3 := hm4033; let u4 := hm4062; let u5 := hm4096; let u6 := hm4099; let u7 := hm4100; let u8 := hm4107; let u9 := hm4119; let u10 := hm4141; let u11 := hm4145; let u12 := hm4146; let u13 := hm4167; let u14 := hm4173; let u15 := hm4180; let u16 := hm4186; let u17 := hm4204; let u18 := hm4205; let u19 := hm4207; let u20 := hm4225; let u21 := of_f (fun u_h => c4394 u_h a0); let u22 := R.transF1 (R.symm 13 19 u21) u10; let u23 := R.transF1 (R.symm 13 19 u21) u13; let u24 := R.transF1 (R.symm 13 19 u21) u1; let u25 := r4_2 hr4012 u9 u22 u15 a0 (R.symmF u18); let u26 := of_f (fun u_h => c4336 u_h u23 a0); let u27 := r4_1 hr4009 u20 u24 u9 u22 u15; let u28 := R.transF2 (R.symm 12 18 u25) (R.symmF u8); let u29 := R.transF1 (R.symm 4 14 u26) u16; let u30 := R.transF1 (R.symm 4 14 u26) u0; let u31 := R.transF2 u26 u3; let u32 := R.symm 12 7 (r4_1 hr4067 u9 u28 (R.symmF u19) u31 u5); let u33 := R.transF1 (R.symm 5 14 u27) u14; let u34 := R.symm 8 0 (r4_4 hr4053 (R.symmF u7) (R.symmF u33) (R.symmF u29) (R.symmF u4) (R.symmF u6)); let u35 := of_f (fun u_h => c4259 u29 u_h u30); let u36 := R.transF1 u32 u17; let u37 := of_f (fun u_h => c4325 u33 u_h u31); let u38 := R.transF1 (R.symm 0 8 u34) (R.symmF u11); let u39 := R.transF2 u35 u2; let u40 := of_f (fun u_h => c4378 u36 u_h u39); R.transC u40 (R.symm 8 16 u37) u38
  exact let u0 := hm3998; let u1 := hm4033; let u2 := hm4057; let u3 := hm4061; let u4 := hm4096; let u5 := hm4100; let u6 := hm4105; let u7 := hm4107; let u8 := hm4119; let u9 := hm4136; let u10 := hm4207; let u11 := hm4209; let u12 := hm4240; let u13 := hm4243; let u14 := of_f (fun u_h => c4395 u_h); let u15 := R.transF1 (R.symm 14 18 u14) u8; let u16 := R.transF1 (R.symm 14 18 u14) u5; let u17 := R.transF1 u14 u2; let u18 := R.transF2 (R.symm 14 18 u14) (R.symmF u7); let u19 := of_f (fun u_h => c4257 u16 u_h u15); let u20 := of_f (fun u_h => c4383 u17 u_h u18); let u21 := R.transF1 (R.symm 9 12 u19) u6; let u22 := R.transF1 (R.symm 9 12 u19) u9; let u23 := R.transF2 (R.symm 4 20 u20) (R.symmF u0); let u24 := r4_2 hr4067 u8 (R.symmF u22) (R.symmF u10) u18 u4; let u25 := of_f (fun u_h => c4345 u21 u23 u_h); R.transC u25 u24 u1

theorem bad24_93 : ¬ PathGood 2 4 (codeToTourney 7 628304) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 628304 c
  have hm4041 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm4089 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4255 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4025 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4052 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4079 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4038 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4187 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4236 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4122 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4123 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4296 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4146 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4281 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4086 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4141 : R.eq 6 19 = false := hm2_of hnomono 0 4 6 rfl
  have hm4293 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4066 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4147 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4280 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4016 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm4090 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4120 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm4171 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4178 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm4251 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4305 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4011 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4023 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4105 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4112 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4163 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4203 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4215 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4261 : R.eq 16 17 = false := hm2_of hnomono 1 6 2 rfl
  have hm4097 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4190 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4259 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4311 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4312 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hr4076 : R.eq 8 1 = false → R.eq 8 15 = false → R.eq 8 20 = false → R.eq 1 15 = false → R.eq 1 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 4 2 0 6 5 rfl
  have hr4144 : R.eq 13 5 = false → R.eq 13 2 = false → R.eq 13 16 = false → R.eq 5 2 = false → R.eq 5 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 5 3 2 1 6 rfl
  have hr4148 : R.eq 7 4 = false → R.eq 7 5 = false → R.eq 7 12 = false → R.eq 4 5 = false → R.eq 4 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 4 1 3 2 5 rfl
  have hr4153 : R.eq 19 17 = false → R.eq 19 12 = false → R.eq 19 13 = false → R.eq 17 12 = false → R.eq 17 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 4 6 2 5 3 rfl
  have hr4173 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 14 = false → R.eq 12 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 2 5 4 6 rfl
  have hr4197 : R.eq 3 6 = false → R.eq 3 19 = false → R.eq 3 20 = false → R.eq 6 19 = false → R.eq 6 20 = false → R.eq 19 20 = false → False := hr4_of hnorain 3 0 4 6 5 rfl
  have hr4258 : R.eq 5 1 = false → R.eq 5 15 = false → R.eq 5 20 = false → R.eq 1 15 = false → R.eq 1 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 3 2 0 6 5 rfl
  have hr4265 : R.eq 12 13 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 13 9 = false → R.eq 13 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 2 5 3 4 6 rfl
  have hr4047 : R.eq 3 10 = false → R.eq 3 14 = false → R.eq 3 19 = false → R.eq 10 14 = false → R.eq 10 19 = false → R.eq 14 19 = false → False := hr4_of hnorain 3 0 5 4 6 rfl
  have hr4073 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4094 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have c4340 : R.eq 1 20 = false → R.eq 8 15 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4041; let u1 := hm4089; let u2 := hm4255; hr4076 (R.symmF u1) a1 a2 u2 a0 u0
  have c4377 : R.eq 2 13 = false → R.eq 5 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4052; let u2 := hm4079; hr4144 (R.symmF u2) (R.symmF a0) a2 (R.symmF u1) a1 u0
  have c4379 : R.eq 4 12 = false → R.eq 5 7 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4187; let u2 := hm4236; hr4148 (R.symmF u1) (R.symmF a1) a2 u0 a0 u2
  have c4383 : R.eq 12 19 = false → R.eq 13 17 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4122; let u1 := hm4123; let u2 := hm4296; hr4153 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4399 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4146; let u1 := hm4236; let u2 := hm4281; hr4173 u1 a0 a1 u2 a2 u0
  have c4417 : R.eq 3 19 = false → R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4086; let u1 := hm4141; let u2 := hm4293; hr4197 u0 a0 a1 u1 a2 u2
  have c4465 : R.eq 1 20 = false → R.eq 5 15 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4041; let u1 := hm4066; let u2 := hm4255; hr4258 (R.symmF u1) a1 a2 u2 a0 u0
  have c4470 : R.eq 9 12 = false → R.eq 12 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4123; let u1 := hm4147; let u2 := hm4280; hr4265 u0 (R.symmF a0) a1 (R.symmF u2) a2 u1
  have c4522 : R.eq 13 19 = true → R.eq 3 20 = false → False := fun a0 a1 => let u0 := hm4016; let u1 := hm4079; let u2 := hm4090; let u3 := hm4120; let u4 := hm4123; let u5 := hm4146; let u6 := hm4171; let u7 := hm4178; let u8 := hm4236; let u9 := hm4251; let u10 := hm4281; let u11 := hm4293; let u12 := hm4305; let u13 := R.transF1 (R.symm 13 19 a0) u12; let u14 := R.transF1 (R.symm 13 19 a0) u0; let u15 := r4_1 hr4047 u3 u13 u7 u14 u5; let u16 := R.transF1 (R.symm 13 19 a0) u4; let u17 := R.transF1 (R.symm 13 19 a0) u1; let u18 := of_f (fun u_h => c4417 u13 a1 u_h); let u19 := R.transF2 u15 u9; let u20 := of_f (fun u_h => c4399 u_h u17 u16); let u21 := R.transF1 (R.symm 6 20 u18) u2; let u22 := R.transF2 (R.symm 5 14 u20) u6; let u23 := R.transF2 (R.symm 5 14 u20) u19; c4465 u21 u23 u22
  have c4523 : R.eq 18 20 = true → False := fun a0 => let u0 := hm4011; let u1 := hm4023; let u2 := hm4079; let u3 := hm4105; let u4 := hm4112; let u5 := hm4163; let u6 := hm4187; let u7 := hm4203; let u8 := hm4215; let u9 := hm4236; let u10 := hm4261; let u11 := hm4280; let u12 := hm4293; let u13 := hm4296; let u14 := R.transF1 (R.symm 18 20 a0) u3; let u15 := of_t (fun u_h => c4522 u_h u14); let u16 := R.transF1 (R.symm 18 20 a0) u4; let u17 := R.symm 19 5 (r4_2 hr4073 u12 (R.symmF u15) (R.symmF u5) (R.symmF u16) (R.symmF u2)); let u18 := R.transF1 (R.symm 5 19 u17) (R.symmF u9); let u19 := of_f (fun u_h => c4383 u18 u_h u15); let u20 := of_f (fun u_h => c4470 u_h u18 u15); let u21 := R.transF1 u19 u0; let u22 := R.transF2 (R.symm 13 17 u19) (R.symmF u10); let u23 := R.transF1 (R.symm 9 12 u20) u1; let u24 := R.transF1 (R.symm 9 12 u20) u8; let u25 := of_f (fun u_h => c4377 u21 u_h u22); let u26 := of_f (fun u_h => c4379 u23 u_h u24); R.transC (R.symm 5 7 u26) u25 u7
  have c4524 : R.eq 12 19 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4011; let u1 := hm4023; let u2 := hm4187; let u3 := hm4203; let u4 := hm4215; let u5 := hm4236; let u6 := hm4261; let u7 := hm4280; let u8 := hm4296; let u9 := of_f (fun u_h => c4383 a0 u_h a1); let u10 := of_f (fun u_h => c4470 u_h a0 a1); let u11 := R.transF1 u9 u0; let u12 := R.transF2 (R.symm 13 17 u9) (R.symmF u6); let u13 := R.transF1 (R.symm 9 12 u10) u1; let u14 := R.transF1 (R.symm 9 12 u10) u4; let u15 := of_f (fun u_h => c4377 u11 u_h u12); let u16 := of_f (fun u_h => c4379 u13 u_h u14); R.transC (R.symm 5 7 u16) u15 u3
  have c4525 : R.eq 13 19 = false → False := fun a0 => let u0 := hm4066; let u1 := hm4079; let u2 := hm4089; let u3 := hm4097; let u4 := hm4147; let u5 := hm4163; let u6 := hm4190; let u7 := hm4236; let u8 := hm4255; let u9 := hm4259; let u10 := hm4293; let u11 := hm4311; let u12 := hm4312; let u13 := of_t (fun u_h => c4523 u_h); let u14 := of_f (fun u_h => c4524 u_h a0); let u15 := R.transF2 (R.symm 12 19 u14) (R.symmF u11); let u16 := R.transF1 u14 u4; let u17 := R.transF1 (R.symm 12 19 u14) u7; let u18 := R.symm 18 8 (r4_1 hr4094 (R.symmF u12) (R.symmF u15) (R.symmF u9) u16 u3); let u19 := R.symm 20 5 (r4_4 hr4073 u10 (R.symmF a0) (R.symmF u17) (R.symmF u5) (R.symmF u1)); let u20 := R.transF2 (R.symm 8 18 u18) u13; let u21 := R.transF2 (R.symm 8 18 u18) (R.symmF u6); let u22 := R.transF1 (R.symm 5 20 u19) u0; c4340 u22 u21 u20
  exact let u0 := hm4016; let u1 := hm4120; let u2 := hm4146; let u3 := hm4171; let u4 := hm4178; let u5 := hm4305; let u6 := of_f (fun u_h => c4525 u_h); let u7 := of_f (fun u_h => c4522 u6 u_h); let u8 := R.transF1 (R.symm 13 19 u6) u5; let u9 := R.transF1 (R.symm 13 19 u6) u0; let u10 := R.transF2 (R.symm 3 20 u7) (R.symmF u3); hr4047 u1 u10 u8 u4 u9 u2

theorem bad24_94 : ¬ PathGood 2 4 (codeToTourney 7 657930) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 657930 c
  have hm4007 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm4017 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4193 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4020 : R.eq 3 15 = false := R.symmF (hm2_of hnomono 6 0 3 rfl)
  have hm4039 : R.eq 15 19 = false := R.symmF (hm2_of hnomono 4 6 0 rfl)
  have hm4170 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4022 : R.eq 1 17 = false := hm2_of hnomono 0 2 6 rfl
  have hm4149 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4199 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm4025 : R.eq 1 15 = false := R.symmF (hm2_of hnomono 6 0 2 rfl)
  have hm4091 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4130 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4168 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4069 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4129 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4240 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4120 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4200 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4203 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4004 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4038 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4226 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4090 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4096 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4157 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4014 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4135 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4027 : R.eq 10 11 = false := R.symmF (hm2_of hnomono 1 5 0 rfl)
  have hm4111 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm3998 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4005 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4040 : R.eq 16 17 = false := R.symmF (hm2_of hnomono 2 6 1 rfl)
  have hm4106 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4128 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4195 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4198 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4003 : R.eq 15 17 = false := R.symmF (hm2_of hnomono 2 6 0 rfl)
  have hm4142 : R.eq 19 20 = false := hm2_of hnomono 4 6 5 rfl
  have hm4223 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4035 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4097 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hr4058 : R.eq 16 11 = false → R.eq 16 13 = false → R.eq 16 5 = false → R.eq 11 13 = false → R.eq 11 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 6 1 5 3 2 rfl
  have hr4105 : R.eq 14 19 = false → R.eq 14 15 = false → R.eq 14 3 = false → R.eq 19 15 = false → R.eq 19 3 = false → R.eq 15 3 = false → False := hr4_of hnorain 5 4 6 0 3 rfl
  have hr4126 : R.eq 10 1 = false → R.eq 10 17 = false → R.eq 10 18 = false → R.eq 1 17 = false → R.eq 1 18 = false → R.eq 17 18 = false → False := hr4_of hnorain 5 0 2 6 3 rfl
  have hr4134 : R.eq 14 19 = false → R.eq 14 15 = false → R.eq 14 1 = false → R.eq 19 15 = false → R.eq 19 1 = false → R.eq 15 1 = false → False := hr4_of hnorain 5 4 6 0 2 rfl
  have hr4144 : R.eq 11 14 = false → R.eq 11 8 = false → R.eq 11 17 = false → R.eq 14 8 = false → R.eq 14 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 1 5 4 2 6 rfl
  have hr4145 : R.eq 19 16 = false → R.eq 19 0 = false → R.eq 19 3 = false → R.eq 16 0 = false → R.eq 16 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 4 6 1 0 3 rfl
  have hr4147 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 11 = false → R.eq 9 7 = false → R.eq 9 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 6 3 4 1 5 rfl
  have hr4167 : R.eq 17 18 = false → R.eq 17 9 = false → R.eq 17 7 = false → R.eq 18 9 = false → R.eq 18 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 2 6 3 4 1 rfl
  have hr4176 : R.eq 5 17 = false → R.eq 5 20 = false → R.eq 5 14 = false → R.eq 17 20 = false → R.eq 17 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 3 2 6 5 4 rfl
  have hr4212 : R.eq 18 5 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 3 2 1 0 rfl
  have hr4231 : R.eq 7 0 = false → R.eq 7 3 = false → R.eq 7 5 = false → R.eq 0 3 = false → R.eq 0 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 4 1 0 3 2 rfl
  have hr4237 : R.eq 11 10 = false → R.eq 11 3 = false → R.eq 11 5 = false → R.eq 10 3 = false → R.eq 10 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 1 5 0 3 2 rfl
  have hr4030 : R.eq 14 19 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 19 18 = false → R.eq 19 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 4 6 3 2 rfl
  have hr4123 : R.eq 11 14 = false → R.eq 11 19 = false → R.eq 11 18 = false → R.eq 14 19 = false → R.eq 14 18 = false → R.eq 19 18 = false → False := hr4_of hnorain 1 5 4 6 3 rfl
  have hr3996 : R.eq 16 11 = false → R.eq 16 13 = false → R.eq 16 9 = false → R.eq 11 13 = false → R.eq 11 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 6 1 5 3 4 rfl
  have hr4008 : R.eq 19 20 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 6 5 3 2 rfl
  have hr4010 : R.eq 20 13 = false → R.eq 20 9 = false → R.eq 20 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 6 5 3 4 2 rfl
  have c4263 : R.eq 5 11 = false → R.eq 5 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4017; let u2 := hm4193; hr4058 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u1)
  have c4301 : R.eq 3 14 = false → R.eq 3 19 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4039; let u2 := hm4170; hr4105 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4316 : R.eq 1 18 = false → R.eq 10 17 = false → R.eq 10 18 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4149; let u2 := hm4199; hr4126 (R.symmF u2) a1 a2 u0 a0 u1
  have c4319 : R.eq 1 14 = false → R.eq 1 19 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4039; let u2 := hm4170; hr4134 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4327 : R.eq 8 11 = false → R.eq 11 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4091; let u1 := hm4130; let u2 := hm4168; hr4144 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4328 : R.eq 0 19 = false → R.eq 3 16 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4069; let u1 := hm4129; let u2 := hm4240; hr4145 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4330 : R.eq 7 18 = false → R.eq 9 11 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm4120; let u1 := hm4200; let u2 := hm4203; hr4147 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4346 : R.eq 7 17 = false → R.eq 7 18 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4120; let u1 := hm4149; let u2 := hm4200; hr4167 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4351 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4038; let u2 := hm4226; hr4176 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4379 : R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4090; let u1 := hm4096; let u2 := hm4157; hr4212 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4396 : R.eq 0 5 = false → R.eq 3 7 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4129; let u2 := hm4135; hr4231 (R.symmF u0) (R.symmF a1) (R.symmF a2) u1 a0 u2
  have c4402 : R.eq 3 11 = false → R.eq 5 10 = false → R.eq 5 11 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4111; let u2 := hm4135; hr4237 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4407 : R.eq 13 19 = true → R.eq 18 20 = true → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4004; let u2 := hm4005; let u3 := hm4007; let u4 := hm4017; let u5 := hm4040; let u6 := hm4069; let u7 := hm4096; let u8 := hm4106; let u9 := hm4111; let u10 := hm4128; let u11 := hm4149; let u12 := hm4168; let u13 := hm4170; let u14 := hm4193; let u15 := hm4195; let u16 := hm4198; let u17 := hm4199; let u18 := hm4200; let u19 := hm4203; let u20 := hm4240; let u21 := R.transF1 (R.symm 13 19 a0) u4; let u22 := R.transF2 (R.symm 13 19 a0) (R.symmF u6); let u23 := R.transF1 (R.symm 13 19 a0) u14; let u24 := R.transF1 a1 u1; let u25 := R.symm 14 5 (r4_2 hr4030 u13 u24 (R.symmF u15) (R.symmF u21) (R.symmF u7)); let u26 := r4_2 hr4123 u12 u23 u13 u24 (R.symmF u15); let u27 := R.transF2 (R.symm 5 14 u25) (R.symmF u12); let u28 := R.transF1 u26 u18; let u29 := of_f (fun u_h => c4263 u27 u_h u22); let u30 := R.symm 16 9 (r4_2 hr3996 (R.symmF u3) (R.symmF u22) u14 (R.symmF u28) (R.symmF u8)); let u31 := R.transF1 a1 u2; let u32 := R.transF2 (R.symm 5 14 u25) (R.symmF u16); let u33 := R.transF1 (R.symm 11 18 u26) u0; let u34 := R.transF1 (R.symm 11 18 u26) u19; let u35 := R.transF1 u29 u20; let u36 := R.transF2 (R.symm 9 16 u30) u5; let u37 := of_f (fun u_h => c4396 u35 u_h u32); let u38 := of_f (fun u_h => c4379 u35 u_h u33); let u39 := of_f (fun u_h => c4346 u_h u34 u36); let u40 := R.transF2 u37 u9; let u41 := R.transF1 (R.symm 0 18 u38) (R.symmF u10); let u42 := R.transF1 (R.symm 7 17 u39) (R.symmF u40); c4316 u41 u42 u31
  have c4408 : R.eq 18 20 = true → False := fun a0 => let u0 := hm4003; let u1 := hm4017; let u2 := hm4022; let u3 := hm4040; let u4 := hm4096; let u5 := hm4128; let u6 := hm4135; let u7 := hm4142; let u8 := hm4170; let u9 := hm4223; let u10 := hm4226; let u11 := hm4240; let u12 := of_t (fun u_h => c4407 u_h a0); let u13 := R.transF1 (R.symm 18 20 a0) u4; let u14 := R.symm 19 5 (r4_2 hr4008 u7 (R.symmF u12) (R.symmF u9) (R.symmF u13) (R.symmF u1)); let u15 := R.transF2 (R.symm 5 19 u14) (R.symmF u8); let u16 := R.transF1 (R.symm 5 19 u14) u6; let u17 := of_f (fun u_h => c4351 u15 u13 u_h); let u18 := R.transF1 u17 u2; let u19 := R.transF2 (R.symm 14 17 u17) (R.symmF u0); let u20 := R.transF2 (R.symm 14 17 u17) (R.symmF u3); let u21 := of_f (fun u_h => c4319 u18 u_h u19); let u22 := of_f (fun u_h => c4301 u_h u16 u19); let u23 := R.transF1 (R.symm 1 19 u21) u5; let u24 := R.transF2 (R.symm 3 14 u22) u20; c4328 u23 u24 u16
  have c4409 : R.eq 5 20 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4003; let u1 := hm4017; let u2 := hm4022; let u3 := hm4040; let u4 := hm4128; let u5 := hm4135; let u6 := hm4142; let u7 := hm4170; let u8 := hm4223; let u9 := hm4226; let u10 := hm4240; let u11 := R.symm 19 5 (r4_2 hr4008 u6 (R.symmF a1) (R.symmF u8) (R.symmF a0) (R.symmF u1)); let u12 := R.transF2 (R.symm 5 19 u11) (R.symmF u7); let u13 := of_f (fun u_h => c4351 u12 a0 u_h); let u14 := R.transF1 (R.symm 5 19 u11) u5; let u15 := R.transF1 u13 u2; let u16 := R.transF2 (R.symm 14 17 u13) (R.symmF u0); let u17 := R.transF2 (R.symm 14 17 u13) (R.symmF u3); let u18 := of_f (fun u_h => c4319 u15 u_h u16); let u19 := of_f (fun u_h => c4301 u_h u14 u16); let u20 := R.transF1 (R.symm 1 19 u18) u4; let u21 := R.transF2 (R.symm 3 14 u19) u17; c4328 u20 u21 u14
  have c4410 : R.eq 5 20 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4096; let u2 := hm4142; let u3 := hm4170; let u4 := hm4195; let u5 := R.transF2 (R.symm 5 20 a0) (R.symmF u2); let u6 := R.symm 14 5 (r4_2 hr4030 u3 a1 (R.symmF u4) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 5 14 u6) a0 u0
  have c4411 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4007; let u1 := hm4017; let u2 := hm4035; let u3 := hm4038; let u4 := hm4069; let u5 := hm4096; let u6 := hm4106; let u7 := hm4149; let u8 := hm4168; let u9 := hm4170; let u10 := hm4193; let u11 := hm4195; let u12 := hm4200; let u13 := hm4223; let u14 := of_t (fun u_h => c4408 u_h); let u15 := of_t (fun u_h => c4410 u_h a0); let u16 := of_f (fun u_h => c4409 u15 u_h); let u17 := R.transF1 (R.symm 13 19 u16) u1; let u18 := R.transF2 (R.symm 13 19 u16) (R.symmF u4); let u19 := R.transF1 (R.symm 13 19 u16) u10; let u20 := R.symm 14 5 (r4_2 hr4030 u9 a0 (R.symmF u11) (R.symmF u17) (R.symmF u5)); let u21 := r4_2 hr4123 u8 u19 u9 a0 (R.symmF u11); let u22 := R.transF2 u20 u3; let u23 := R.transF2 (R.symm 5 14 u20) (R.symmF u8); let u24 := R.transF2 (R.symm 11 18 u21) u14; let u25 := R.transF1 u21 u12; let u26 := R.transF2 (R.symm 11 18 u21) (R.symmF u7); let u27 := of_f (fun u_h => c4327 u_h u26 u22); let u28 := of_f (fun u_h => c4263 u23 u_h u18); let u29 := R.symm 16 9 (r4_2 hr3996 (R.symmF u0) (R.symmF u18) u10 (R.symmF u25) (R.symmF u6)); let u30 := R.transF2 (R.symm 8 11 u27) u24; let u31 := R.transF2 (R.symm 8 11 u27) u10; let u32 := R.transF2 u28 u15; let u33 := R.transF2 (R.symm 9 16 u29) u32; hr4010 (R.symmF u13) (R.symmF u33) (R.symmF u30) (R.symmF u6) (R.symmF u31) (R.symmF u2)
  exact let u0 := hm4005; let u1 := hm4035; let u2 := hm4038; let u3 := hm4096; let u4 := hm4097; let u5 := hm4149; let u6 := hm4168; let u7 := hm4198; let u8 := hm4200; let u9 := hm4203; let u10 := hm4226; let u11 := of_f (fun u_h => c4411 u_h); let u12 := R.transF2 (R.symm 14 18 u11) (R.symmF u5); let u13 := R.transF1 u11 u3; let u14 := R.transF1 (R.symm 14 18 u11) u7; let u15 := R.transF1 (R.symm 14 18 u11) u6; let u16 := of_f (fun u_h => c4351 u13 u_h u12); let u17 := of_f (fun u_h => c4330 u14 u_h u15); let u18 := R.transF2 (R.symm 5 20 u16) (R.symmF u0); let u19 := R.transF1 (R.symm 9 11 u17) u4; let u20 := R.transF1 (R.symm 9 11 u17) u1; let u21 := of_f (fun u_h => c4402 u19 u18 u_h); let u22 := of_f (fun u_h => c4327 u20 u_h u12); R.transC u21 u22 u2

theorem bad24_95 : ¬ PathGood 2 4 (codeToTourney 7 534324) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 534324 c
  have hm4021 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4114 : R.eq 17 19 = false := R.symmF (hm2_of hnomono 4 6 2 rfl)
  have hm4179 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm4050 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4118 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4140 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4087 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4112 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4180 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4035 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4127 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4099 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4157 : R.eq 9 19 = false := hm2_of hnomono 3 4 6 rfl
  have hm4191 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4163 : R.eq 8 19 = false := hm2_of hnomono 2 4 6 rfl
  have hm4032 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm4067 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4185 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm3994 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4002 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4052 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm4121 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4143 : R.eq 4 13 = false := hm2_of hnomono 1 3 5 rfl
  have hm4173 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm3995 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4023 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm4033 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm4072 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4073 : R.eq 16 19 = false := R.symmF (hm2_of hnomono 4 6 1 rfl)
  have hm4102 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm4119 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4123 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm4154 : R.eq 14 19 = false := hm2_of hnomono 5 4 6 rfl
  have hm4174 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4175 : R.eq 18 19 = false := R.symmF (hm2_of hnomono 4 6 3 rfl)
  have hm4218 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4219 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm4005 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4071 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4015 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hr4066 : R.eq 19 17 = false → R.eq 19 1 = false → R.eq 19 10 = false → R.eq 17 1 = false → R.eq 17 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 4 6 2 0 5 rfl
  have hr4088 : R.eq 18 13 = false → R.eq 18 12 = false → R.eq 18 8 = false → R.eq 13 12 = false → R.eq 13 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 6 3 5 2 4 rfl
  have hr4150 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 3 4 1 2 rfl
  have hr4184 : R.eq 19 17 = false → R.eq 19 5 = false → R.eq 19 3 = false → R.eq 17 5 = false → R.eq 17 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 4 6 2 3 0 rfl
  have hr4206 : R.eq 12 5 = false → R.eq 12 9 = false → R.eq 12 19 = false → R.eq 5 9 = false → R.eq 5 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 5 2 3 4 6 rfl
  have hr4210 : R.eq 13 12 = false → R.eq 13 8 = false → R.eq 13 19 = false → R.eq 12 8 = false → R.eq 12 19 = false → R.eq 8 19 = false → False := hr4_of hnorain 3 5 2 4 6 rfl
  have hr4214 : R.eq 16 4 = false → R.eq 16 9 = false → R.eq 16 6 = false → R.eq 4 9 = false → R.eq 4 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 6 1 3 4 0 rfl
  have hr4014 : R.eq 11 4 = false → R.eq 11 9 = false → R.eq 11 19 = false → R.eq 4 9 = false → R.eq 4 19 = false → R.eq 9 19 = false → False := hr4_of hnorain 5 1 3 4 6 rfl
  have hr4045 : R.eq 13 14 = false → R.eq 13 19 = false → R.eq 13 17 = false → R.eq 14 19 = false → R.eq 14 17 = false → R.eq 19 17 = false → False := hr4_of hnorain 3 5 4 6 2 rfl
  have hr4009 : R.eq 13 12 = false → R.eq 13 8 = false → R.eq 13 6 = false → R.eq 12 8 = false → R.eq 12 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 3 5 2 4 0 rfl
  have hr4070 : R.eq 19 18 = false → R.eq 19 13 = false → R.eq 19 12 = false → R.eq 18 13 = false → R.eq 18 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 4 6 3 5 2 rfl
  have hr4055 : R.eq 8 19 = false → R.eq 8 18 = false → R.eq 8 3 = false → R.eq 19 18 = false → R.eq 19 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 2 4 6 3 0 rfl
  have hr4013 : R.eq 17 8 = false → R.eq 17 6 = false → R.eq 17 10 = false → R.eq 8 6 = false → R.eq 8 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 6 2 4 0 5 rfl
  have c4248 : R.eq 1 19 = false → R.eq 10 17 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4114; let u2 := hm4179; hr4066 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4261 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4118; let u2 := hm4140; hr4088 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4304 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4087; let u1 := hm4112; let u2 := hm4180; hr4150 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4328 : R.eq 3 17 = false → R.eq 3 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4114; let u2 := hm4127; hr4184 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4348 : R.eq 5 19 = false → R.eq 9 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4099; let u1 := hm4157; let u2 := hm4191; hr4206 (R.symmF u2) (R.symmF a1) a2 u0 a0 u1
  have c4352 : R.eq 8 13 = false → R.eq 12 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4118; let u2 := hm4163; hr4210 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4356 : R.eq 4 6 = false → R.eq 6 16 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4067; let u2 := hm4185; hr4214 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u2)
  have c4366 : R.eq 13 19 = true → R.eq 12 18 = false → False := fun a0 a1 => let u0 := hm3994; let u1 := hm4002; let u2 := hm4052; let u3 := hm4067; let u4 := hm4118; let u5 := hm4121; let u6 := hm4140; let u7 := hm4143; let u8 := hm4157; let u9 := hm4163; let u10 := hm4173; let u11 := hm4180; let u12 := R.transF1 a0 u9; let u13 := of_f (fun u_h => c4261 u12 u_h a1); let u14 := R.transF1 (R.symm 8 18 u13) u2; let u15 := R.transF1 (R.symm 8 18 u13) u1; let u16 := of_f (fun u_h => c4304 u_h u14 u15); let u17 := R.transF1 (R.symm 13 19 a0) u7; let u18 := R.transF1 (R.symm 13 19 a0) u10; let u19 := R.transF2 u16 u0; hr4014 (R.symmF u5) (R.symmF u19) u18 u3 u17 u8
  have c4368 : R.eq 12 19 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm3995; let u1 := hm4002; let u2 := hm4023; let u3 := hm4033; let u4 := hm4050; let u5 := hm4052; let u6 := hm4072; let u7 := hm4073; let u8 := hm4102; let u9 := hm4114; let u10 := hm4118; let u11 := hm4119; let u12 := hm4123; let u13 := hm4140; let u14 := hm4154; let u15 := hm4174; let u16 := hm4175; let u17 := hm4179; let u18 := hm4180; let u19 := hm4191; let u20 := hm4218; let u21 := hm4219; let u22 := R.transF1 (R.symm 12 19 a0) u15; let u23 := R.transF2 (R.symm 12 19 a0) (R.symmF u16); let u24 := R.transF1 (R.symm 12 19 a0) u21; let u25 := R.transF2 (R.symm 12 19 a0) (R.symmF u7); let u26 := R.transF1 (R.symm 12 19 a0) u19; let u27 := of_f (fun u_h => c4248 u22 u_h u24); let u28 := R.transF1 (R.symm 10 17 u27) (R.symmF u2); let u29 := r4_2 hr4045 u20 a1 u14 u28 (R.symmF u9); let u30 := R.transF1 u29 u12; let u31 := R.transF1 (R.symm 10 17 u27) u8; let u32 := R.transF1 (R.symm 10 17 u27) u3; let u33 := R.transF1 u29 u32; let u34 := of_f (fun u_h => c4261 u30 u_h u23); let u35 := R.symm 12 6 (r4_4 hr4009 (R.symmF u10) (R.symmF u30) (R.symmF u33) (R.symmF u4) (R.symmF u11)); let u36 := of_f (fun u_h => c4328 u31 u_h u26); let u37 := R.transF1 (R.symm 8 18 u34) u5; let u38 := R.transF1 (R.symm 8 18 u34) u1; let u39 := R.trans 6 12 19 u35 a0; let u40 := R.transF2 (R.symm 6 12 u35) u25; let u41 := R.transF1 (R.symm 3 19 u36) (R.symmF u0); let u42 := of_f (fun u_h => c4304 u_h u37 u38); let u43 := R.transF1 u39 u41; let u44 := R.transF2 u42 u6; c4356 u43 u40 u44
  have c4369 : R.eq 12 19 = false → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4005; let u1 := hm4023; let u2 := hm4033; let u3 := hm4050; let u4 := hm4071; let u5 := hm4102; let u6 := hm4114; let u7 := hm4118; let u8 := hm4119; let u9 := hm4123; let u10 := hm4127; let u11 := hm4140; let u12 := hm4154; let u13 := hm4163; let u14 := hm4175; let u15 := hm4180; let u16 := hm4218; let u17 := R.symm 18 12 (r4_4 hr4070 (R.symmF u14) (R.symmF a1) (R.symmF a0) (R.symmF u11) (R.symmF u7)); let u18 := of_f (fun u_h => c4352 u_h a0 a1); let u19 := R.transF1 u17 u15; let u20 := R.transF1 (R.symm 12 18 u17) u3; let u21 := R.transF2 u18 u9; let u22 := of_f (fun u_h => c4348 u_h u19 a0); let u23 := r4_4 hr4045 u16 a1 u21 u12 (R.symmF u6); let u24 := R.transF1 (R.symm 5 19 u22) u10; let u25 := R.transF1 (R.symm 14 17 u23) u0; let u26 := R.transF1 (R.symm 14 17 u23) u1; let u27 := R.symm 8 3 (r4_2 hr4055 u13 u20 (R.symmF u14) (R.symmF u24) (R.symmF u4)); let u28 := r4_4 hr4013 (R.symmF u9) (R.symmF u25) (R.symmF u26) (R.symmF u8) u2; R.transC u27 u28 u5
  have c4370 : R.eq 13 19 = false → False := fun a0 => let u0 := of_t (fun u_h => c4368 u_h a0); c4369 u0 a0
  exact let u0 := hm4015; let u1 := hm4118; let u2 := hm4180; let u3 := of_f (fun u_h => c4370 u_h); let u4 := of_f (fun u_h => c4366 u3 u_h); let u5 := R.transF1 (R.symm 13 19 u3) u1; let u6 := R.transF1 (R.symm 13 19 u3) u0; let u7 := R.transF1 u4 u2; c4348 u6 u7 u5

end TournamentEdgeColor.MaxLean
