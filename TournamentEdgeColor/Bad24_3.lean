/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.MaxLeanCore

@[expose] public section
namespace TournamentEdgeColor.MaxLean

theorem bad24_96 : ¬ PathGood 2 4 (codeToTourney 7 1066244) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1066244 c
  have hm3999 : R.eq 10 20 = false := hm2_of hnomono 0 5 6 rfl
  have hm4005 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4017 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4085 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm4109 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4071 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4136 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4049 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4137 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm3998 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4014 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4066 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm4010 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4134 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4184 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4036 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm4051 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4103 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4120 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4132 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4018 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm4021 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm4117 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm3993 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4020 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4140 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4038 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4069 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4089 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm4001 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4027 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm4119 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4033 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4011 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4050 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4182 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm4186 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4068 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4142 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4155 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm4165 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hr4056 : R.eq 0 10 = false → R.eq 0 20 = false → R.eq 0 19 = false → R.eq 10 20 = false → R.eq 10 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 1 0 5 6 4 rfl
  have hr4115 : R.eq 10 20 = false → R.eq 10 19 = false → R.eq 10 7 = false → R.eq 20 19 = false → R.eq 20 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 0 5 6 4 1 rfl
  have hr4043 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 4 1 2 0 rfl
  have hr4061 : R.eq 20 19 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 19 9 = false → R.eq 19 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 5 6 4 3 1 rfl
  have hr4065 : R.eq 20 19 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 5 6 4 1 2 rfl
  have hr4076 : R.eq 8 14 = false → R.eq 8 20 = false → R.eq 8 18 = false → R.eq 14 20 = false → R.eq 14 18 = false → R.eq 20 18 = false → False := hr4_of hnorain 2 4 5 6 3 rfl
  have hr4118 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 6 4 5 3 2 rfl
  have hr4123 : R.eq 16 2 = false → R.eq 16 8 = false → R.eq 16 6 = false → R.eq 2 8 = false → R.eq 2 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 6 1 2 4 0 rfl
  have hr4126 : R.eq 8 14 = false → R.eq 8 11 = false → R.eq 8 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 2 4 5 1 0 rfl
  have hr4128 : R.eq 19 6 = false → R.eq 19 10 = false → R.eq 19 11 = false → R.eq 6 10 = false → R.eq 6 11 = false → R.eq 10 11 = false → False := hr4_of hnorain 6 4 0 5 1 rfl
  have hr4147 : R.eq 19 14 = false → R.eq 19 11 = false → R.eq 19 2 = false → R.eq 14 11 = false → R.eq 14 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 6 4 5 1 2 rfl
  have hr4148 : R.eq 8 9 = false → R.eq 8 4 = false → R.eq 8 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 4 3 1 0 rfl
  have hr4154 : R.eq 5 8 = false → R.eq 5 14 = false → R.eq 5 11 = false → R.eq 8 14 = false → R.eq 8 11 = false → R.eq 14 11 = false → False := hr4_of hnorain 3 2 4 5 1 rfl
  have hr4159 : R.eq 19 9 = false → R.eq 19 3 = false → R.eq 19 10 = false → R.eq 9 3 = false → R.eq 9 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 6 4 3 0 5 rfl
  have hr4166 : R.eq 8 7 = false → R.eq 8 0 = false → R.eq 8 10 = false → R.eq 7 0 = false → R.eq 7 10 = false → R.eq 0 10 = false → False := hr4_of hnorain 2 4 1 0 5 rfl
  have hr4170 : R.eq 6 10 = false → R.eq 6 13 = false → R.eq 6 4 = false → R.eq 10 13 = false → R.eq 10 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 0 5 3 1 rfl
  have hr4174 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 20 18 = false → R.eq 20 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 4 5 6 3 1 rfl
  have hr4007 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 4 5 3 1 rfl
  have hr4026 : R.eq 19 14 = false → R.eq 19 11 = false → R.eq 19 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 6 4 5 1 0 rfl
  have hr4004 : R.eq 8 6 = false → R.eq 8 10 = false → R.eq 8 11 = false → R.eq 6 10 = false → R.eq 6 11 = false → R.eq 10 11 = false → False := hr4_of hnorain 2 4 0 5 1 rfl
  have c4192 : R.eq 0 19 = false → R.eq 7 10 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4005; let u2 := hm4017; let u3 := hm4085; let u4 := hm4109; let u5 := r4_1 hr4056 u3 a0 u0 a2 (R.symmF u4); let u6 := R.transF1 (R.symm 0 20 u5) (R.symmF u1); hr4115 u0 a2 (R.symmF a1) (R.symmF u4) (R.symmF u6) (R.symmF u2)
  have c4204 : R.eq 1 7 = false → R.eq 1 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4071; let u2 := hm4136; hr4043 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4213 : R.eq 0 19 = false → R.eq 0 20 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4085; let u2 := hm4109; hr4056 u1 a1 a0 u0 a2 (R.symmF u2)
  have c4217 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4049; let u1 := hm4109; let u2 := hm4137; hr4061 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4221 : R.eq 2 19 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4071; let u2 := hm4109; hr4065 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4228 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4014; let u2 := hm4066; hr4076 u2 a1 a0 u0 a2 (R.symmF u1)
  have c4259 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4134; let u2 := hm4184; hr4118 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4262 : R.eq 2 6 = false → R.eq 6 16 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4051; let u2 := hm4103; hr4123 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c4265 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4066; let u1 := hm4120; let u2 := hm4132; hr4126 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4267 : R.eq 6 11 = false → R.eq 10 19 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4021; let u2 := hm4117; hr4128 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c4280 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4132; let u2 := hm4134; hr4147 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4281 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4049; let u2 := hm4140; hr4148 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4286 : R.eq 5 11 = false → R.eq 8 11 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4066; let u2 := hm4132; hr4154 u0 a2 a0 u1 a1 (R.symmF u2)
  have c4290 : R.eq 3 19 = false → R.eq 9 10 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4069; let u1 := hm4089; let u2 := hm4137; hr4159 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4296 : R.eq 0 8 = false → R.eq 7 10 = false → R.eq 8 10 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4005; let u2 := hm4085; hr4166 (R.symmF u0) (R.symmF a0) a2 (R.symmF u1) a1 u2
  have c4299 : R.eq 4 6 = false → R.eq 6 13 = false → R.eq 4 10 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4027; let u2 := hm4119; hr4170 u0 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u2)
  have c4303 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4014; let u2 := hm4033; hr4174 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4314 : R.eq 4 20 = true → R.eq 18 19 = true → False := fun a0 a1 => let u0 := hm3998; let u1 := hm3999; let u2 := hm4011; let u3 := hm4027; let u4 := hm4050; let u5 := hm4085; let u6 := hm4103; let u7 := hm4109; let u8 := hm4117; let u9 := hm4119; let u10 := hm4134; let u11 := hm4182; let u12 := hm4184; let u13 := hm4186; let u14 := R.transF2 (R.symm 4 20 a0) (R.symmF u7); let u15 := R.transF2 (R.symm 4 20 a0) (R.symmF u1); let u16 := R.transF2 (R.symm 4 20 a0) (R.symmF u11); let u17 := R.transF1 (R.symm 18 19 a1) u4; let u18 := R.transF2 (R.symm 4 20 a0) (R.symmF u0); let u19 := R.symm 19 13 (r4_1 hr4007 (R.symmF u10) (R.symmF u14) (R.symmF u12) (R.symmF u18) (R.symmF u9)); let u20 := R.transF1 u19 u8; let u21 := R.transF1 (R.symm 13 19 u19) u3; let u22 := of_f (fun u_h => c4299 u_h u20 u15); let u23 := of_f (fun u_h => c4290 u17 u_h u21); let u24 := R.transF1 (R.symm 4 6 u22) u2; let u25 := R.transF2 (R.symm 4 6 u22) u6; let u26 := R.transF2 u22 u16; let u27 := R.transF1 u23 u5; let u28 := of_f (fun u_h => c4262 u24 u26 u_h); let u29 := of_f (fun u_h => c4281 u_h u27 u25); R.transC u29 u28 u13
  have c4315 : R.eq 18 19 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4011; let u2 := hm4017; let u3 := hm4018; let u4 := hm4033; let u5 := hm4036; let u6 := hm4050; let u7 := hm4109; let u8 := hm4120; let u9 := hm4132; let u10 := hm4134; let u11 := hm4137; let u12 := hm4140; let u13 := of_t (fun u_h => c4314 u_h a0); let u14 := R.transF1 (R.symm 18 19 a0) u6; let u15 := R.transF1 a0 u10; let u16 := of_f (fun u_h => c4303 u_h u13 u15); let u17 := R.transF1 (R.symm 4 14 u16) u12; let u18 := R.transF1 (R.symm 4 14 u16) u1; let u19 := R.transF1 (R.symm 18 19 a0) u4; let u20 := of_f (fun u_h => c4217 u19 u13 u_h); let u21 := R.transF2 (R.symm 9 20 u20) (R.symmF u0); let u22 := of_f (fun u_h => c4290 u14 u21 u_h); let u23 := R.transF1 u22 u2; let u24 := R.transF1 (R.symm 10 19 u22) (R.symmF u3); let u25 := R.symm 19 0 (r4_2 hr4026 (R.symmF u10) (R.symmF u24) (R.symmF u9) (R.symmF u17) (R.symmF u8)); let u26 := of_f (fun u_h => c4280 u18 u_h u24); let u27 := R.trans 0 19 2 u25 (R.symm 2 19 u26); let u28 := R.transF2 (R.symm 0 2 u27) u5; let u29 := of_f (fun u_h => c4296 u28 u23 u_h); let u30 := of_f (fun u_h => c4265 u28 u17 u_h); R.transC (R.symm 8 10 u29) u30 u3
  have c4316 : R.eq 11 19 = true → False := fun a0 => let u0 := hm3993; let u1 := hm3999; let u2 := hm4001; let u3 := hm4005; let u4 := hm4018; let u5 := hm4021; let u6 := hm4036; let u7 := hm4068; let u8 := hm4071; let u9 := hm4085; let u10 := hm4103; let u11 := hm4109; let u12 := hm4117; let u13 := hm4119; let u14 := hm4120; let u15 := hm4134; let u16 := hm4136; let u17 := hm4137; let u18 := hm4140; let u19 := hm4142; let u20 := hm4155; let u21 := hm4165; let u22 := hm4184; let u23 := of_t (fun u_h => c4315 u_h); let u24 := R.transF1 (R.symm 11 19 a0) u14; let u25 := R.transF1 a0 u12; let u26 := R.transF1 (R.symm 11 19 a0) u4; let u27 := R.transF2 (R.symm 11 19 a0) (R.symmF u23); let u28 := R.transF1 (R.symm 11 19 a0) u0; let u29 := of_f (fun u_h => c4213 u24 u_h u26); let u30 := of_f (fun u_h => c4192 u24 u_h u26); let u31 := R.transF1 (R.symm 0 20 u29) (R.symmF u18); let u32 := R.transF1 (R.symm 0 20 u29) (R.symmF u3); let u33 := R.transF1 u30 u20; let u34 := R.transF1 (R.symm 7 10 u30) (R.symmF u2); let u35 := of_f (fun u_h => c4221 u28 u_h u32); let u36 := of_f (fun u_h => c4204 u33 u_h u28); let u37 := r4_2 hr4004 (R.symmF u10) u34 u5 u25 u4; let u38 := R.transF1 (R.symm 2 20 u35) (R.symmF u6); let u39 := R.transF1 (R.symm 1 19 u36) (R.symmF u21); let u40 := R.transF2 (R.symm 8 11 u37) u27; let u41 := of_f (fun u_h => c4228 u40 u38 u_h); let u42 := R.transF1 u41 u7; let u43 := of_f (fun u_h => c4259 u42 u39 u_h); let u44 := R.transF1 (R.symm 13 19 u43) u19; let u45 := R.transF1 (R.symm 13 19 u43) u13; let u46 := of_f (fun u_h => c4290 u44 u_h u26); let u47 := of_f (fun u_h => c4217 u45 u31 u_h); R.transC (R.symm 9 10 u46) u47 u1
  have c4317 : R.eq 5 11 = true → R.eq 4 20 = false → R.eq 14 18 = true → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4027; let u2 := hm4068; let u3 := hm4109; let u4 := hm4119; let u5 := hm4134; let u6 := hm4137; let u7 := hm4142; let u8 := hm4184; let u9 := of_t (fun u_h => c4316 u_h); let u10 := R.transF1 a2 u2; let u11 := R.transF2 (R.symm 5 11 a0) u9; let u12 := of_f (fun u_h => c4259 u10 u11 u_h); let u13 := R.transF1 (R.symm 13 19 u12) u7; let u14 := R.transF1 (R.symm 13 19 u12) u1; let u15 := of_f (fun u_h => c4290 u13 u_h u14); let u16 := R.transF1 (R.symm 13 19 u12) u4; let u17 := R.transF2 (R.symm 9 10 u15) u0; c4217 u16 a1 u17
  have c4318 : R.eq 8 11 = true → False := fun a0 => let u0 := hm4017; let u1 := hm4018; let u2 := hm4103; let u3 := hm4120; let u4 := of_t (fun u_h => c4316 u_h); let u5 := R.transF1 a0 u3; let u6 := R.transF1 (R.symm 8 11 a0) u2; let u7 := R.transF2 (R.symm 8 11 a0) (R.symmF u1); let u8 := of_f (fun u_h => c4296 u5 u_h u7); let u9 := of_f (fun u_h => c4267 u6 u_h u4); R.transC u8 u9 u0
  have c4319 : R.eq 14 18 = true → R.eq 4 20 = false → False := fun a0 a1 => let u0 := hm4068; let u1 := of_t (fun u_h => c4318 u_h); let u2 := of_t (fun u_h => c4317 u_h a1 a0); let u3 := R.transF1 a0 u0; c4286 u2 u1 u3
  have c4320 : R.eq 4 14 = true → False := fun a0 => let u0 := hm4011; let u1 := hm4036; let u2 := hm4120; let u3 := hm4132; let u4 := hm4134; let u5 := hm4140; let u6 := of_t (fun u_h => c4316 u_h); let u7 := of_t (fun u_h => c4318 u_h); let u8 := R.transF1 (R.symm 4 14 a0) u5; let u9 := R.transF1 (R.symm 4 14 a0) u0; let u10 := of_f (fun u_h => c4265 u_h u8 u7); let u11 := R.symm 19 0 (r4_2 hr4026 (R.symmF u4) (R.symmF u6) (R.symmF u3) (R.symmF u8) (R.symmF u2)); let u12 := of_f (fun u_h => c4280 u9 u_h u6); let u13 := R.transF2 (R.symm 0 8 u10) (R.symmF u1); R.transC u11 (R.symm 2 19 u12) u13
  have c4321 : R.eq 4 20 = false → False := fun a0 => let u0 := of_t (fun u_h => c4320 u_h); let u1 := of_f (fun u_h => c4303 u0 a0 u_h); c4319 u1 a0
  exact let u0 := hm3999; let u1 := hm4011; let u2 := hm4027; let u3 := hm4085; let u4 := hm4103; let u5 := hm4109; let u6 := hm4117; let u7 := hm4119; let u8 := hm4134; let u9 := hm4142; let u10 := hm4182; let u11 := hm4184; let u12 := hm4186; let u13 := of_t (fun u_h => c4320 u_h); let u14 := of_f (fun u_h => c4321 u_h); let u15 := R.transF2 (R.symm 4 20 u14) (R.symmF u5); let u16 := R.transF2 (R.symm 4 20 u14) (R.symmF u0); let u17 := R.transF2 (R.symm 4 20 u14) (R.symmF u10); let u18 := R.symm 19 13 (r4_1 hr4007 (R.symmF u8) (R.symmF u15) (R.symmF u11) (R.symmF u13) (R.symmF u7)); let u19 := R.transF1 (R.symm 13 19 u18) u9; let u20 := R.transF1 u18 u6; let u21 := R.transF1 (R.symm 13 19 u18) u2; let u22 := of_f (fun u_h => c4290 u19 u_h u21); let u23 := of_f (fun u_h => c4299 u_h u20 u16); let u24 := R.transF1 u22 u3; let u25 := R.transF1 (R.symm 4 6 u23) u1; let u26 := R.transF2 u23 u17; let u27 := R.transF2 (R.symm 4 6 u23) u4; let u28 := of_f (fun u_h => c4281 u_h u24 u27); let u29 := of_f (fun u_h => c4262 u25 u26 u_h); R.transC u28 u29 u12

theorem bad24_97 : ¬ PathGood 2 4 (codeToTourney 7 1067266) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1067266 c
  have hm4008 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4050 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4075 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4059 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4123 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4145 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm3999 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4065 : R.eq 11 20 = false := hm2_of hnomono 1 5 6 rfl
  have hm4144 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4024 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4154 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4156 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4112 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4113 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4176 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm4182 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4004 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4021 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4046 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4091 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm4116 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4141 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4019 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4074 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm4106 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4131 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4178 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4006 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm4076 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4094 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4135 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4147 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4148 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4168 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4034 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hr4030 : R.eq 18 5 = false → R.eq 18 8 = false → R.eq 18 7 = false → R.eq 5 8 = false → R.eq 5 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 6 3 2 4 1 rfl
  have hr4067 : R.eq 20 19 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 19 9 = false → R.eq 19 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 5 6 4 3 1 rfl
  have hr4124 : R.eq 1 2 = false → R.eq 1 11 = false → R.eq 1 20 = false → R.eq 2 11 = false → R.eq 2 20 = false → R.eq 11 20 = false → False := hr4_of hnorain 0 2 1 5 6 rfl
  have hr4136 : R.eq 19 7 = false → R.eq 19 11 = false → R.eq 19 13 = false → R.eq 7 11 = false → R.eq 7 13 = false → R.eq 11 13 = false → False := hr4_of hnorain 6 4 1 5 3 rfl
  have hr4163 : R.eq 4 11 = false → R.eq 4 20 = false → R.eq 4 19 = false → R.eq 11 20 = false → R.eq 11 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 3 1 5 6 4 rfl
  have hr4171 : R.eq 20 16 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 16 0 = false → R.eq 16 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 6 1 0 2 rfl
  have hr4173 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 20 18 = false → R.eq 20 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 4 5 6 3 1 rfl
  have hr4181 : R.eq 19 14 = false → R.eq 19 12 = false → R.eq 19 2 = false → R.eq 14 12 = false → R.eq 14 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 4 5 2 1 rfl
  have hr4017 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 4 5 3 1 rfl
  have hr4058 : R.eq 20 19 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 19 9 = false → R.eq 19 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 5 6 4 3 0 rfl
  have hr4000 : R.eq 20 19 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 5 6 4 3 2 rfl
  have hr3994 : R.eq 5 8 = false → R.eq 5 14 = false → R.eq 5 20 = false → R.eq 8 14 = false → R.eq 8 20 = false → R.eq 14 20 = false → False := hr4_of hnorain 3 2 4 5 6 rfl
  have hr4003 : R.eq 19 7 = false → R.eq 19 11 = false → R.eq 19 12 = false → R.eq 7 11 = false → R.eq 7 12 = false → R.eq 11 12 = false → False := hr4_of hnorain 6 4 1 5 2 rfl
  have c4191 : R.eq 5 7 = false → R.eq 7 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4050; let u2 := hm4075; hr4030 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4211 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4059; let u1 := hm4123; let u2 := hm4145; hr4067 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4251 : R.eq 1 11 = false → R.eq 1 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4065; let u2 := hm4144; hr4124 u2 a0 a1 u0 a2 u1
  have c4260 : R.eq 7 13 = false → R.eq 11 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4154; let u2 := hm4156; hr4136 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4279 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4065; let u1 := hm4112; let u2 := hm4123; hr4163 u1 a1 a0 u0 a2 (R.symmF u2)
  have c4285 : R.eq 0 20 = false → R.eq 1 16 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4113; let u1 := hm4176; let u2 := hm4182; hr4171 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4287 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4021; let u2 := hm4046; hr4173 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4293 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4091; let u1 := hm4116; let u2 := hm4141; hr4181 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4298 : R.eq 4 20 = false → R.eq 12 19 = true → False := fun a0 a1 => let u0 := hm4019; let u1 := hm4050; let u2 := hm4074; let u3 := hm4075; let u4 := hm4106; let u5 := hm4131; let u6 := hm4141; let u7 := hm4154; let u8 := hm4156; let u9 := hm4178; let u10 := R.transF1 (R.symm 12 19 a1) u4; let u11 := of_f (fun u_h => c4279 u_h a0 u10); let u12 := R.transF2 (R.symm 4 19 u11) (R.symmF u6); let u13 := R.transF1 (R.symm 4 19 u11) (R.symmF u5); let u14 := of_f (fun u_h => c4287 u12 a0 u_h); let u15 := of_f (fun u_h => c4260 u_h u10 u13); let u16 := R.transF1 (R.symm 14 18 u14) u2; let u17 := R.transF1 u15 u0; let u18 := of_f (fun u_h => c4191 u17 u_h u16); let u19 := R.transF1 (R.symm 14 18 u14) u9; R.transC (R.symm 7 13 u15) u18 u19
  have c4299 : R.eq 12 19 = true → False := fun a0 => let u0 := hm4004; let u1 := hm4006; let u2 := hm4019; let u3 := hm4059; let u4 := hm4076; let u5 := hm4094; let u6 := hm4123; let u7 := hm4131; let u8 := hm4135; let u9 := hm4141; let u10 := hm4144; let u11 := hm4145; let u12 := hm4147; let u13 := hm4148; let u14 := hm4168; let u15 := hm4176; let u16 := hm4178; let u17 := hm4182; let u18 := of_f (fun u_h => c4298 u_h a0); let u19 := R.transF1 (R.symm 4 20 u18) u12; let u20 := R.transF2 (R.symm 4 20 u18) (R.symmF u6); let u21 := R.transF2 (R.symm 4 20 u18) (R.symmF u0); let u22 := R.transF1 (R.symm 4 20 u18) (R.symmF u3); let u23 := R.symm 19 13 (r4_1 hr4017 (R.symmF u9) (R.symmF u20) (R.symmF u16) (R.symmF u21) (R.symmF u7)); let u24 := R.transF1 (R.symm 13 19 u23) u13; let u25 := R.transF1 (R.symm 13 19 u23) u2; let u26 := R.symm 20 3 (r4_2 hr4058 (R.symmF u6) (R.symmF u22) (R.symmF u11) (R.symmF u24) (R.symmF u4)); let u27 := R.symm 20 5 (r4_2 hr4000 (R.symmF u6) (R.symmF u22) (R.symmF u11) (R.symmF u25) (R.symmF u5)); let u28 := R.transF1 (R.symm 3 20 u26) u14; let u29 := R.transF1 (R.symm 5 20 u27) u8; let u30 := of_f (fun u_h => c4285 u19 u_h u28); let u31 := of_f (fun u_h => c4251 u_h u28 u29); R.transC (R.symm 1 11 u31) u30 u1
  have c4300 : R.eq 4 20 = true → False := fun a0 => let u0 := hm4004; let u1 := hm4006; let u2 := hm4019; let u3 := hm4059; let u4 := hm4076; let u5 := hm4094; let u6 := hm4123; let u7 := hm4131; let u8 := hm4135; let u9 := hm4141; let u10 := hm4144; let u11 := hm4145; let u12 := hm4147; let u13 := hm4148; let u14 := hm4168; let u15 := hm4176; let u16 := hm4178; let u17 := hm4182; let u18 := R.transF1 (R.symm 4 20 a0) u12; let u19 := R.transF2 (R.symm 4 20 a0) (R.symmF u6); let u20 := R.transF2 (R.symm 4 20 a0) (R.symmF u0); let u21 := R.transF1 (R.symm 4 20 a0) (R.symmF u3); let u22 := R.symm 19 13 (r4_1 hr4017 (R.symmF u9) (R.symmF u19) (R.symmF u16) (R.symmF u20) (R.symmF u7)); let u23 := R.transF1 (R.symm 13 19 u22) u13; let u24 := R.transF1 (R.symm 13 19 u22) u2; let u25 := R.symm 20 3 (r4_2 hr4058 (R.symmF u6) (R.symmF u21) (R.symmF u11) (R.symmF u23) (R.symmF u4)); let u26 := R.symm 20 5 (r4_2 hr4000 (R.symmF u6) (R.symmF u21) (R.symmF u11) (R.symmF u24) (R.symmF u5)); let u27 := R.transF1 (R.symm 3 20 u25) u14; let u28 := R.transF1 (R.symm 5 20 u26) u8; let u29 := of_f (fun u_h => c4285 u18 u_h u27); let u30 := of_f (fun u_h => c4251 u_h u27 u28); R.transC (R.symm 1 11 u30) u29 u1
  have c4301 : R.eq 4 19 = false → False := fun a0 => let u0 := hm3999; let u1 := hm4004; let u2 := hm4034; let u3 := hm4050; let u4 := hm4074; let u5 := hm4094; let u6 := hm4123; let u7 := hm4135; let u8 := hm4145; let u9 := of_t (fun u_h => c4299 u_h); let u10 := of_t (fun u_h => c4300 u_h); let u11 := of_f (fun u_h => c4211 a0 u10 u_h); let u12 := of_f (fun u_h => c4279 a0 u10 u_h); let u13 := R.transF1 (R.symm 9 20 u11) u2; let u14 := R.transF1 (R.symm 9 20 u11) u5; let u15 := R.transF1 (R.symm 11 19 u12) u0; let u16 := r4_1 hr3994 u3 u14 u4 u13 u1; let u17 := of_f (fun u_h => c4293 u_h u15 u9); R.transC u17 (R.symm 5 14 u16) u7
  exact let u0 := hm4019; let u1 := hm4024; let u2 := hm4050; let u3 := hm4074; let u4 := hm4075; let u5 := hm4091; let u6 := hm4106; let u7 := hm4112; let u8 := hm4131; let u9 := hm4141; let u10 := hm4154; let u11 := hm4156; let u12 := of_t (fun u_h => c4299 u_h); let u13 := of_t (fun u_h => c4300 u_h); let u14 := of_f (fun u_h => c4301 u_h); let u15 := R.transF2 (R.symm 4 19 u14) (R.symmF u9); let u16 := R.transF1 (R.symm 4 19 u14) (R.symmF u8); let u17 := R.transF1 (R.symm 4 19 u14) (R.symmF u7); let u18 := of_f (fun u_h => c4287 u15 u13 u_h); let u19 := r4_4 hr4003 (R.symmF u1) (R.symmF u17) (R.symmF u12) u11 u6; let u20 := of_f (fun u_h => c4260 u_h u17 u16); let u21 := R.transF1 (R.symm 14 18 u18) u5; let u22 := R.transF1 (R.symm 14 18 u18) u3; let u23 := R.transF2 (R.symm 7 12 u19) u21; let u24 := R.transF1 u20 u0; c4191 u24 u23 u22

theorem bad24_98 : ¬ PathGood 2 4 (codeToTourney 7 1100034) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1100034 c
  have hm4009 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4232 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm4241 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4001 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4192 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4202 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4049 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm4092 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm4220 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4043 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4221 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm4034 : R.eq 10 11 = false := R.symmF (hm2_of hnomono 1 5 0 rfl)
  have hm4134 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm4139 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4029 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4064 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4079 : R.eq 11 20 = false := hm2_of hnomono 1 5 6 rfl
  have hm4156 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4062 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4094 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4028 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4074 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4025 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4045 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4057 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4166 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4180 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4236 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4047 : R.eq 15 16 = false := hm2_of hnomono 0 6 1 rfl
  have hm4072 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4095 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4185 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4189 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4208 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4005 : R.eq 15 17 = false := hm2_of hnomono 0 6 2 rfl
  have hm4091 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4024 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4140 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hr4018 : R.eq 14 20 = false → R.eq 14 16 = false → R.eq 14 0 = false → R.eq 20 16 = false → R.eq 20 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 4 5 6 1 0 rfl
  have hr4030 : R.eq 2 11 = false → R.eq 2 13 = false → R.eq 2 3 = false → R.eq 11 13 = false → R.eq 11 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 2 1 5 3 0 rfl
  have hr4108 : R.eq 3 1 = false → R.eq 3 8 = false → R.eq 3 14 = false → R.eq 1 8 = false → R.eq 1 14 = false → R.eq 8 14 = false → False := hr4_of hnorain 3 0 2 4 5 rfl
  have hr4133 : R.eq 14 20 = false → R.eq 14 17 = false → R.eq 14 2 = false → R.eq 20 17 = false → R.eq 20 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 4 5 6 2 1 rfl
  have hr4142 : R.eq 4 11 = false → R.eq 4 10 = false → R.eq 4 15 = false → R.eq 11 10 = false → R.eq 11 15 = false → R.eq 10 15 = false → False := hr4_of hnorain 3 1 5 0 6 rfl
  have hr4196 : R.eq 14 10 = false → R.eq 14 15 = false → R.eq 14 18 = false → R.eq 10 15 = false → R.eq 10 18 = false → R.eq 15 18 = false → False := hr4_of hnorain 4 5 0 6 3 rfl
  have hr4214 : R.eq 4 11 = false → R.eq 4 20 = false → R.eq 4 19 = false → R.eq 11 20 = false → R.eq 11 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 3 1 5 6 4 rfl
  have hr4235 : R.eq 15 18 = false → R.eq 15 5 = false → R.eq 15 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 0 6 3 2 4 rfl
  have hr4238 : R.eq 11 20 = false → R.eq 11 18 = false → R.eq 11 3 = false → R.eq 20 18 = false → R.eq 20 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 1 5 6 3 0 rfl
  have hr4022 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 4 5 3 1 rfl
  have hr4111 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 14 13 = false → R.eq 14 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 6 4 5 3 0 rfl
  have hr4023 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 11 = false → R.eq 9 4 = false → R.eq 9 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 6 4 3 1 5 rfl
  have hr4008 : R.eq 14 13 = false → R.eq 14 3 = false → R.eq 14 15 = false → R.eq 13 3 = false → R.eq 13 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 4 5 3 0 6 rfl
  have hr3997 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 20 18 = false → R.eq 20 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 4 5 6 3 0 rfl
  have hr3993 : R.eq 11 10 = false → R.eq 11 15 = false → R.eq 11 19 = false → R.eq 10 15 = false → R.eq 10 19 = false → R.eq 15 19 = false → False := hr4_of hnorain 1 5 0 6 4 rfl
  have hr4083 : R.eq 14 13 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 5 3 1 0 rfl
  have c4244 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4232; let u2 := hm4241; hr4018 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4247 : R.eq 2 3 = false → R.eq 3 11 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4192; let u2 := hm4202; hr4030 u0 a2 a0 u2 (R.symmF a1) (R.symmF u1)
  have c4293 : R.eq 1 14 = false → R.eq 3 8 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4049; let u1 := hm4092; let u2 := hm4220; hr4108 (R.symmF u2) a1 a2 u0 a0 u1
  have c4312 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4043; let u2 := hm4221; hr4133 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4316 : R.eq 4 10 = false → R.eq 4 15 = false → R.eq 11 15 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4134; let u2 := hm4139; hr4142 u2 a0 a1 (R.symmF u0) a2 u1
  have c4360 : R.eq 10 18 = false → R.eq 14 15 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4029; let u1 := hm4064; let u2 := hm4134; hr4196 (R.symmF u0) a1 a2 u2 a0 u1
  have c4374 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4079; let u1 := hm4139; let u2 := hm4156; hr4214 u1 a1 a0 u0 a2 (R.symmF u2)
  have c4392 : R.eq 5 15 = false → R.eq 8 15 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4062; let u1 := hm4064; let u2 := hm4094; hr4235 u1 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u0
  have c4394 : R.eq 3 11 = false → R.eq 3 20 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4074; let u2 := hm4079; hr4238 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4399 : R.eq 11 19 = true → R.eq 18 19 = true → False := fun a0 a1 => let u0 := hm4025; let u1 := hm4045; let u2 := hm4057; let u3 := hm4074; let u4 := hm4139; let u5 := hm4166; let u6 := hm4180; let u7 := hm4192; let u8 := hm4202; let u9 := hm4236; let u10 := R.transF1 (R.symm 11 19 a0) u4; let u11 := R.transF1 (R.symm 11 19 a0) (R.symmF u8); let u12 := R.symm 14 4 (r4_4 hr4022 (R.symmF u6) (R.symmF u11) (R.symmF u10) (R.symmF u9) (R.symmF u5)); let u13 := R.transF2 u12 u2; let u14 := R.transF2 (R.symm 11 19 a0) (R.symmF u1); let u15 := R.transF1 (R.symm 18 19 a1) u3; let u16 := R.symm 14 3 (r4_4 hr4111 (R.symmF u6) (R.symmF u11) (R.symmF u15) (R.symmF u9) (R.symmF u7)); let u17 := R.transF2 u16 u0; let u18 := of_f (fun u_h => c4360 u_h u17 u13); let u19 := R.transF2 (R.symm 4 14 u12) u17; let u20 := R.transF1 u18 u2; c4316 u20 u19 u14
  have c4400 : R.eq 18 19 = true → False := fun a0 => let u0 := hm4009; let u1 := hm4025; let u2 := hm4045; let u3 := hm4047; let u4 := hm4057; let u5 := hm4072; let u6 := hm4095; let u7 := hm4139; let u8 := hm4166; let u9 := hm4180; let u10 := hm4185; let u11 := hm4189; let u12 := hm4192; let u13 := hm4208; let u14 := hm4232; let u15 := hm4236; let u16 := hm4241; let u17 := of_t (fun u_h => c4399 u_h a0); let u18 := R.transF1 (R.symm 18 19 a0) u4; let u19 := R.transF1 a0 u17; let u20 := of_f (fun u_h => c4374 u18 u_h u17); let u21 := r4_4 hr4023 (R.symmF u10) (R.symmF u18) (R.symmF u17) (R.symmF u5) u7; let u22 := R.transF1 (R.symm 4 20 u20) u11; let u23 := R.transF2 (R.symm 4 20 u20) (R.symmF u0); let u24 := R.symm 19 13 (r4_1 hr4022 (R.symmF u9) (R.symmF u18) (R.symmF u15) (R.symmF u23) (R.symmF u8)); let u25 := R.transF1 (R.symm 9 11 u21) u6; let u26 := of_f (fun u_h => c4394 u25 u_h u19); let u27 := R.transF2 (R.symm 3 20 u26) (R.symmF u0); let u28 := R.transF2 (R.symm 13 19 u24) (R.symmF u2); let u29 := r4_2 hr4008 (R.symmF u15) (R.symmF u27) (R.symmF u12) u28 u1; let u30 := R.transF1 u29 u13; let u31 := R.transF2 (R.symm 14 15 u29) u3; c4244 u30 u22 u31
  have c4401 : R.eq 14 15 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4005; let u1 := hm4009; let u2 := hm4025; let u3 := hm4028; let u4 := hm4047; let u5 := hm4074; let u6 := hm4079; let u7 := hm4091; let u8 := hm4192; let u9 := hm4202; let u10 := hm4208; let u11 := hm4221; let u12 := hm4232; let u13 := hm4236; let u14 := hm4241; let u15 := R.transF1 a0 u10; let u16 := R.transF1 a0 u2; let u17 := R.transF2 (R.symm 14 15 a0) u0; let u18 := R.transF2 (R.symm 14 15 a0) u4; let u19 := of_f (fun u_h => c4244 u15 u_h u18); let u20 := R.symm 20 3 (r4_4 hr3997 u1 a1 (R.symmF u16) (R.symmF u3) (R.symmF u5)); let u21 := R.transF1 (R.symm 0 20 u19) (R.symmF u7); let u22 := R.transF1 u20 u21; let u23 := R.transF2 (R.symm 3 20 u20) (R.symmF u6); let u24 := of_f (fun u_h => c4312 u_h u21 u17); let u25 := of_f (fun u_h => c4247 u22 u23 u_h); R.transC (R.symm 2 13 u25) u24 u13
  have c4402 : R.eq 11 15 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4009; let u1 := hm4025; let u2 := hm4064; let u3 := hm4192; let u4 := hm4202; let u5 := hm4236; let u6 := of_t (fun u_h => c4401 u_h a1); let u7 := R.transF1 a0 u1; let u8 := R.transF2 (R.symm 11 15 a0) u2; let u9 := R.transF1 (R.symm 11 15 a0) (R.symmF u4); let u10 := R.symm 14 3 (r4_1 hr4008 (R.symmF u5) u6 (R.symmF u3) u9 u1); let u11 := of_f (fun u_h => c4394 u7 u_h u8); R.transC (R.symm 3 14 u10) u11 u0
  have c4403 : R.eq 14 15 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4034; let u1 := hm4045; let u2 := hm4057; let u3 := hm4134; let u4 := hm4139; let u5 := hm4166; let u6 := hm4180; let u7 := hm4202; let u8 := hm4236; let u9 := of_t (fun u_h => c4400 u_h); let u10 := of_f (fun u_h => c4360 u_h a0 a1); let u11 := of_t (fun u_h => c4402 u_h a1); let u12 := R.transF2 (R.symm 10 18 u10) u9; let u13 := R.transF1 u10 u2; let u14 := r4_2 hr3993 (R.symmF u0) u11 u3 u12 u1; let u15 := of_f (fun u_h => c4316 u13 u_h u11); let u16 := R.transF1 (R.symm 11 19 u14) u4; let u17 := R.transF1 (R.symm 11 19 u14) (R.symmF u7); let u18 := R.transF2 (R.symm 4 15 u15) (R.symmF a0); hr4022 (R.symmF u6) (R.symmF u17) (R.symmF u16) (R.symmF u8) (R.symmF u18) (R.symmF u5)
  have c4404 : R.eq 14 18 = false → False := fun a0 => let u0 := of_t (fun u_h => c4401 u_h a0); c4403 u0 a0
  exact let u0 := hm4024; let u1 := hm4025; let u2 := hm4057; let u3 := hm4064; let u4 := hm4074; let u5 := hm4092; let u6 := hm4140; let u7 := hm4166; let u8 := hm4189; let u9 := hm4192; let u10 := hm4208; let u11 := hm4220; let u12 := hm4236; let u13 := of_f (fun u_h => c4404 u_h); let u14 := R.transF1 u13 u4; let u15 := R.transF2 (R.symm 14 18 u13) (R.symmF u3); let u16 := R.transF1 u13 u2; let u17 := R.transF1 (R.symm 14 18 u13) u5; let u18 := r4_4 hr4008 (R.symmF u12) (R.symmF u14) u15 (R.symmF u9) u1; let u19 := R.transF1 u18 u10; let u20 := R.transF1 (R.symm 13 15 u18) u0; let u21 := R.symm 14 0 (r4_2 hr4083 (R.symmF u12) (R.symmF u16) (R.symmF u7) (R.symmF u19) (R.symmF u8)); let u22 := of_f (fun u_h => c4392 u20 u_h u17); let u23 := R.transF1 (R.symm 0 14 u21) (R.symmF u6); let u24 := R.transF1 u22 u1; c4293 u23 u24 u14

theorem bad24_99 : ¬ PathGood 2 4 (codeToTourney 7 1069186) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1069186 c
  have hm4000 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4079 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm4156 : R.eq 7 14 = false := hm2_of hnomono 1 4 5 rfl
  have hm4016 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4042 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4070 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4040 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4041 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4112 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4154 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm4037 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4120 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4017 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4131 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4157 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm4009 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4182 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4001 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm4183 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4091 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4135 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4165 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4078 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4103 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4169 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4044 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4061 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4074 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4077 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4104 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4123 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4130 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4134 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4139 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4158 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm4122 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4140 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4143 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4033 : R.eq 2 7 = false → R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 14 = false → R.eq 7 20 = false → R.eq 14 20 = false → False := hr4_of hnorain 2 1 4 5 6 rfl
  have hr4047 : R.eq 8 12 = false → R.eq 8 20 = false → R.eq 8 18 = false → R.eq 12 20 = false → R.eq 12 18 = false → R.eq 20 18 = false → False := hr4_of hnorain 4 2 5 6 3 rfl
  have hr4071 : R.eq 20 18 = false → R.eq 20 4 = false → R.eq 20 7 = false → R.eq 18 4 = false → R.eq 18 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 5 6 3 1 4 rfl
  have hr4080 : R.eq 1 12 = false → R.eq 1 20 = false → R.eq 1 19 = false → R.eq 12 20 = false → R.eq 12 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 0 2 5 6 4 rfl
  have hr4102 : R.eq 19 6 = false → R.eq 19 1 = false → R.eq 19 12 = false → R.eq 6 1 = false → R.eq 6 12 = false → R.eq 1 12 = false → False := hr4_of hnorain 6 4 0 2 5 rfl
  have hr4111 : R.eq 19 14 = false → R.eq 19 10 = false → R.eq 19 1 = false → R.eq 14 10 = false → R.eq 14 1 = false → R.eq 10 1 = false → False := hr4_of hnorain 6 4 5 0 2 rfl
  have hr4121 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 6 4 5 3 2 rfl
  have hr4136 : R.eq 7 14 = false → R.eq 7 20 = false → R.eq 7 18 = false → R.eq 14 20 = false → R.eq 14 18 = false → R.eq 20 18 = false → False := hr4_of hnorain 1 4 5 6 3 rfl
  have hr4150 : R.eq 7 8 = false → R.eq 7 12 = false → R.eq 7 10 = false → R.eq 8 12 = false → R.eq 8 10 = false → R.eq 12 10 = false → False := hr4_of hnorain 1 4 2 5 0 rfl
  have hr4177 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 12 = false → R.eq 9 5 = false → R.eq 9 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 6 4 3 2 5 rfl
  have hr4184 : R.eq 2 7 = false → R.eq 2 14 = false → R.eq 2 10 = false → R.eq 7 14 = false → R.eq 7 10 = false → R.eq 14 10 = false → False := hr4_of hnorain 2 1 4 5 0 rfl
  have hr3993 : R.eq 19 9 = false → R.eq 19 3 = false → R.eq 19 1 = false → R.eq 9 3 = false → R.eq 9 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 6 4 3 0 2 rfl
  have hr4022 : R.eq 19 8 = false → R.eq 19 12 = false → R.eq 19 10 = false → R.eq 8 12 = false → R.eq 8 10 = false → R.eq 12 10 = false → False := hr4_of hnorain 6 4 2 5 0 rfl
  have hr4013 : R.eq 10 1 = false → R.eq 10 2 = false → R.eq 10 7 = false → R.eq 1 2 = false → R.eq 1 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 5 0 2 1 4 rfl
  have hr4046 : R.eq 14 11 = false → R.eq 14 0 = false → R.eq 14 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 4 5 1 0 2 rfl
  have hr4096 : R.eq 14 13 = false → R.eq 14 3 = false → R.eq 14 1 = false → R.eq 13 3 = false → R.eq 13 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 4 5 3 0 2 rfl
  have hr3995 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 20 18 = false → R.eq 20 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 4 5 6 3 0 rfl
  have c4193 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4079; let u2 := hm4156; hr4033 u1 a0 a1 u2 a2 u0
  have c4199 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4042; let u2 := hm4070; hr4047 u1 a1 a0 u2 a2 (R.symmF u0)
  have c4210 : R.eq 4 20 = false → R.eq 7 18 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4040; let u2 := hm4041; hr4071 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4214 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4070; let u1 := hm4112; let u2 := hm4154; hr4080 u2 a1 a0 u0 a2 (R.symmF u1)
  have c4228 : R.eq 1 19 = false → R.eq 6 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4037; let u1 := hm4120; let u2 := hm4154; hr4102 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4235 : R.eq 1 14 = false → R.eq 1 19 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4131; let u2 := hm4157; hr4111 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4243 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4131; let u2 := hm4182; hr4121 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4250 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4016; let u2 := hm4156; hr4136 u2 a1 a0 u0 a2 (R.symmF u1)
  have c4260 : R.eq 7 10 = false → R.eq 8 10 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4042; let u2 := hm4183; hr4150 u0 a2 a0 u1 a1 (R.symmF u2)
  have c4280 : R.eq 5 19 = false → R.eq 9 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4091; let u1 := hm4135; let u2 := hm4165; hr4177 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4284 : R.eq 2 10 = false → R.eq 7 10 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4079; let u2 := hm4156; hr4184 u1 a2 a0 u2 a1 (R.symmF u0)
  have c4287 : R.eq 12 19 = true → R.eq 3 19 = false → False := fun a0 a1 => let u0 := hm4078; let u1 := hm4091; let u2 := hm4103; let u3 := hm4131; let u4 := hm4135; let u5 := hm4154; let u6 := hm4157; let u7 := hm4165; let u8 := hm4169; let u9 := hm4182; let u10 := hm4183; let u11 := R.transF1 (R.symm 12 19 a0) (R.symmF u2); let u12 := R.transF1 (R.symm 12 19 a0) u7; let u13 := of_f (fun u_h => c4243 u_h u12 u11); let u14 := R.transF1 (R.symm 12 19 a0) u5; let u15 := R.symm 9 1 (r4_4 hr3993 (R.symmF u4) (R.symmF a1) (R.symmF u14) (R.symmF u0) (R.symmF u8)); let u16 := R.transF1 (R.symm 12 19 a0) u10; let u17 := R.transF1 (R.symm 5 14 u13) (R.symmF u1); let u18 := of_f (fun u_h => c4235 u_h u14 u16); R.transC (R.symm 1 9 u15) u18 u17
  have c4288 : R.eq 18 19 = true → False := fun a0 => let u0 := hm4001; let u1 := hm4042; let u2 := hm4044; let u3 := hm4061; let u4 := hm4070; let u5 := hm4074; let u6 := hm4077; let u7 := hm4078; let u8 := hm4079; let u9 := hm4104; let u10 := hm4123; let u11 := hm4130; let u12 := hm4134; let u13 := hm4135; let u14 := hm4139; let u15 := hm4154; let u16 := hm4156; let u17 := hm4157; let u18 := hm4158; let u19 := hm4169; let u20 := hm4183; let u21 := R.transF1 (R.symm 18 19 a0) u3; let u22 := of_t (fun u_h => c4287 u_h u21); let u23 := R.transF1 a0 u22; let u24 := R.transF1 a0 u14; let u25 := R.transF1 (R.symm 18 19 a0) u6; let u26 := of_f (fun u_h => c4199 u24 u_h u23); let u27 := of_f (fun u_h => c4280 u25 u_h u22); let u28 := R.transF1 (R.symm 8 20 u26) u2; let u29 := R.transF1 (R.symm 8 20 u26) u0; let u30 := R.transF1 u27 u15; let u31 := of_f (fun u_h => c4193 u_h u28 u29); let u32 := R.transF1 (R.symm 2 14 u31) u5; let u33 := R.symm 19 1 (r4_2 hr3993 (R.symmF u13) (R.symmF u21) (R.symmF u7) (R.symmF u30) (R.symmF u19)); let u34 := R.transF1 (R.symm 1 19 u33) (R.symmF u17); let u35 := r4_4 hr4022 (R.symmF u14) (R.symmF u22) (R.symmF u34) u1 (R.symmF u20); let u36 := R.transF1 (R.symm 8 10 u35) u0; let u37 := R.transF1 (R.symm 8 10 u35) u2; let u38 := r4_4 hr4013 (R.symmF u17) (R.symmF u37) (R.symmF u36) u12 u8; let u39 := R.transF2 (R.symm 1 7 u38) u18; let u40 := R.transF2 (R.symm 1 7 u38) u16; hr4046 (R.symmF u11) (R.symmF u32) (R.symmF u40) (R.symmF u10) (R.symmF u39) u9
  have c4289 : R.eq 2 10 = false → R.eq 7 10 = false → False := fun a0 a1 => let u0 := hm4074; let u1 := hm4079; let u2 := hm4104; let u3 := hm4123; let u4 := hm4130; let u5 := hm4134; let u6 := hm4156; let u7 := hm4157; let u8 := hm4158; let u9 := r4_4 hr4013 (R.symmF u7) (R.symmF a0) (R.symmF a1) u5 u1; let u10 := of_f (fun u_h => c4284 a0 a1 u_h); let u11 := R.transF2 (R.symm 1 7 u9) u8; let u12 := R.transF2 (R.symm 1 7 u9) u6; let u13 := R.transF1 (R.symm 2 14 u10) u0; hr4046 (R.symmF u4) (R.symmF u13) (R.symmF u12) (R.symmF u3) (R.symmF u11) u2
  have c4290 : R.eq 8 10 = true → False := fun a0 => let u0 := hm4001; let u1 := hm4044; let u2 := R.transF1 (R.symm 8 10 a0) u0; let u3 := R.transF1 (R.symm 8 10 a0) u1; c4289 u3 u2
  have c4291 : R.eq 12 19 = false → False := fun a0 => let u0 := hm4000; let u1 := hm4042; let u2 := hm4061; let u3 := hm4112; let u4 := hm4120; let u5 := hm4122; let u6 := hm4139; let u7 := hm4140; let u8 := hm4143; let u9 := hm4154; let u10 := hm4156; let u11 := hm4157; let u12 := hm4169; let u13 := hm4182; let u14 := hm4183; let u15 := of_t (fun u_h => c4288 u_h); let u16 := of_t (fun u_h => c4290 u_h); let u17 := R.symm 19 10 (r4_2 hr4022 (R.symmF u6) (R.symmF a0) u1 u16 (R.symmF u14)); let u18 := R.transF2 (R.symm 10 19 u17) u3; let u19 := R.transF1 (R.symm 10 19 u17) u11; let u20 := R.transF2 (R.symm 10 19 u17) (R.symmF u15); let u21 := of_f (fun u_h => c4214 u19 u_h a0); let u22 := of_f (fun u_h => c4228 u19 u_h a0); let u23 := R.transF2 (R.symm 1 20 u21) (R.symmF u0); let u24 := R.transF1 (R.symm 6 12 u22) (R.symmF u7); let u25 := of_f (fun u_h => c4260 u_h u16 u24); let u26 := R.transF2 (R.symm 7 10 u25) u18; let u27 := R.transF2 (R.symm 7 10 u25) u20; let u28 := of_f (fun u_h => c4250 u27 u26 u_h); let u29 := of_f (fun u_h => c4210 u_h u27 u26); let u30 := R.transF1 u28 u2; let u31 := R.trans 1 20 4 u21 (R.symm 4 20 u29); let u32 := R.symm 13 1 (r4_4 hr4096 (R.symmF u13) (R.symmF u30) (R.symmF u23) (R.symmF u8) (R.symmF u12)); R.transC (R.symm 1 4 u31) u32 u5
  exact let u0 := hm4000; let u1 := hm4016; let u2 := hm4061; let u3 := hm4077; let u4 := hm4103; let u5 := hm4112; let u6 := hm4131; let u7 := hm4165; let u8 := hm4182; let u9 := of_f (fun u_h => c4291 u_h); let u10 := of_f (fun u_h => c4287 u9 u_h); let u11 := R.transF1 (R.symm 12 19 u9) (R.symmF u4); let u12 := R.transF1 (R.symm 12 19 u9) u7; let u13 := R.transF2 (R.symm 3 19 u10) u5; let u14 := R.transF2 (R.symm 3 19 u10) (R.symmF u6); let u15 := of_f (fun u_h => c4243 u_h u12 u11); let u16 := r4_1 hr3995 u0 (R.symmF u14) (R.symmF u1) (R.symmF u13) (R.symmF u2); R.transC u15 u16 u3

theorem bad24_100 : ¬ PathGood 2 4 (codeToTourney 7 1067521) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1067521 c
  have hm4006 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4123 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4135 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm3996 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4016 : R.eq 10 11 = false := R.symmF (hm2_of hnomono 1 5 0 rfl)
  have hm4039 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4010 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4063 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4108 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4011 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4060 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4125 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4051 : R.eq 11 20 = false := hm2_of hnomono 1 5 6 rfl
  have hm4088 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4126 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4128 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4093 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4118 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4146 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4075 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4106 : R.eq 0 11 = false := hm2_of hnomono 0 1 5 rfl
  have hm4113 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4013 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4048 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4099 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4103 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4139 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4072 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm3999 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4024 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4029 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4092 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4074 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm4086 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4035 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4091 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4105 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hr4007 : R.eq 11 13 = false → R.eq 11 5 = false → R.eq 11 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 1 5 3 2 0 rfl
  have hr4030 : R.eq 8 2 = false → R.eq 8 11 = false → R.eq 8 10 = false → R.eq 2 11 = false → R.eq 2 10 = false → R.eq 11 10 = false → False := hr4_of hnorain 4 2 1 5 0 rfl
  have hr4047 : R.eq 20 18 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 6 3 2 1 rfl
  have hr4059 : R.eq 18 9 = false → R.eq 18 14 = false → R.eq 18 10 = false → R.eq 9 14 = false → R.eq 9 10 = false → R.eq 14 10 = false → False := hr4_of hnorain 6 3 4 5 0 rfl
  have hr4094 : R.eq 11 20 = false → R.eq 11 18 = false → R.eq 11 9 = false → R.eq 20 18 = false → R.eq 20 9 = false → R.eq 18 9 = false → False := hr4_of hnorain 1 5 6 3 4 rfl
  have hr4100 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 11 = false → R.eq 9 7 = false → R.eq 9 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 6 3 4 1 5 rfl
  have hr4110 : R.eq 20 18 = false → R.eq 20 9 = false → R.eq 20 6 = false → R.eq 18 9 = false → R.eq 18 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 5 6 3 4 0 rfl
  have hr4122 : R.eq 14 13 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 4 5 3 0 1 rfl
  have hr4145 : R.eq 9 14 = false → R.eq 9 10 = false → R.eq 9 0 = false → R.eq 14 10 = false → R.eq 14 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 3 4 5 0 1 rfl
  have hr4004 : R.eq 19 14 = false → R.eq 19 10 = false → R.eq 19 0 = false → R.eq 14 10 = false → R.eq 14 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 6 4 5 0 1 rfl
  have hr4071 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 14 13 = false → R.eq 14 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 6 4 5 3 0 rfl
  have hr4073 : R.eq 19 6 = false → R.eq 19 0 = false → R.eq 19 11 = false → R.eq 6 0 = false → R.eq 6 11 = false → R.eq 0 11 = false → False := hr4_of hnorain 6 4 0 1 5 rfl
  have hr4001 : R.eq 0 11 = false → R.eq 0 20 = false → R.eq 0 18 = false → R.eq 11 20 = false → R.eq 11 18 = false → R.eq 20 18 = false → False := hr4_of hnorain 0 1 5 6 3 rfl
  have hr3993 : R.eq 19 7 = false → R.eq 19 11 = false → R.eq 19 10 = false → R.eq 7 11 = false → R.eq 7 10 = false → R.eq 11 10 = false → False := hr4_of hnorain 6 4 1 5 0 rfl
  have hr4036 : R.eq 0 11 = false → R.eq 0 20 = false → R.eq 0 19 = false → R.eq 11 20 = false → R.eq 11 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 0 1 5 6 4 rfl
  have hr4037 : R.eq 18 9 = false → R.eq 18 14 = false → R.eq 18 12 = false → R.eq 9 14 = false → R.eq 9 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 6 3 4 5 2 rfl
  have hr4040 : R.eq 3 0 = false → R.eq 3 11 = false → R.eq 3 12 = false → R.eq 0 11 = false → R.eq 0 12 = false → R.eq 11 12 = false → False := hr4_of hnorain 3 0 1 5 2 rfl
  have hr4005 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 4 5 3 1 rfl
  have hr3992 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 20 18 = false → R.eq 20 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 4 5 6 3 0 rfl
  have c4150 : R.eq 1 11 = false → R.eq 1 13 = false → R.eq 5 11 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4123; let u2 := hm4135; hr4007 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4155 : R.eq 2 10 = false → R.eq 8 10 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4016; let u2 := hm4039; hr4030 (R.symmF u2) a2 a1 u0 a0 (R.symmF u1)
  have c4160 : R.eq 2 18 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4063; let u2 := hm4108; hr4047 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4168 : R.eq 9 10 = false → R.eq 10 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4060; let u2 := hm4125; hr4059 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4187 : R.eq 9 11 = false → R.eq 11 18 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4051; let u2 := hm4125; hr4094 u1 a1 (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u2)
  have c4190 : R.eq 7 18 = false → R.eq 9 11 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4125; let u2 := hm4126; hr4100 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4196 : R.eq 6 18 = false → R.eq 6 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4125; let u2 := hm4128; hr4110 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4205 : R.eq 0 13 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4093; let u1 := hm4118; let u2 := hm4146; hr4122 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4218 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4060; let u2 := hm4075; hr4145 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4222 : R.eq 11 19 = true → R.eq 3 19 = false → False := fun a0 a1 => let u0 := hm4011; let u1 := hm4016; let u2 := hm4075; let u3 := hm4093; let u4 := hm4106; let u5 := hm4113; let u6 := hm4118; let u7 := hm4123; let u8 := hm4146; let u9 := R.transF1 (R.symm 11 19 a0) (R.symmF u7); let u10 := R.transF1 (R.symm 11 19 a0) u4; let u11 := R.transF1 (R.symm 11 19 a0) u1; let u12 := R.symm 14 0 (r4_4 hr4004 (R.symmF u5) (R.symmF u11) (R.symmF u10) (R.symmF u0) (R.symmF u2)); let u13 := R.transF1 (R.symm 0 14 u12) (R.symmF u3); hr4071 (R.symmF u5) (R.symmF u9) (R.symmF a1) (R.symmF u8) (R.symmF u13) (R.symmF u6)
  have c4223 : R.eq 18 19 = true → False := fun a0 => let u0 := hm4010; let u1 := hm4013; let u2 := hm4016; let u3 := hm4048; let u4 := hm4051; let u5 := hm4060; let u6 := hm4075; let u7 := hm4099; let u8 := hm4103; let u9 := hm4106; let u10 := hm4113; let u11 := hm4125; let u12 := hm4126; let u13 := hm4128; let u14 := hm4139; let u15 := R.transF1 (R.symm 18 19 a0) u3; let u16 := of_t (fun u_h => c4222 u_h u15); let u17 := R.transF1 a0 u10; let u18 := R.transF1 a0 u1; let u19 := R.transF1 a0 u16; let u20 := of_f (fun u_h => c4190 u18 u_h u19); let u21 := R.transF1 (R.symm 9 11 u20) u13; let u22 := R.transF2 (R.symm 9 11 u20) (R.symmF u2); let u23 := R.symm 19 0 (r4_1 hr4073 (R.symmF u8) (R.symmF u16) (R.symmF u14) u21 u9); let u24 := of_f (fun u_h => c4168 u22 u_h u17); let u25 := R.transF2 (R.symm 0 19 u23) u7; let u26 := R.transF1 (R.symm 10 18 u24) u6; hr4001 u9 u25 u26 u4 u19 (R.symmF u0)
  have c4224 : R.eq 3 14 = true → R.eq 10 19 = false → False := fun a0 a1 => let u0 := hm4010; let u1 := hm4011; let u2 := hm4013; let u3 := hm4016; let u4 := hm4048; let u5 := hm4051; let u6 := hm4060; let u7 := hm4075; let u8 := hm4088; let u9 := hm4093; let u10 := hm4099; let u11 := hm4106; let u12 := hm4113; let u13 := hm4125; let u14 := hm4126; let u15 := R.transF2 (R.symm 3 14 a0) u12; let u16 := R.transF2 a0 u4; let u17 := of_t (fun u_h => c4222 u_h u15); let u18 := r4_4 hr3993 (R.symmF u2) (R.symmF u17) (R.symmF a1) u14 (R.symmF u3); let u19 := R.transF1 (R.symm 7 10 u18) (R.symmF u8); let u20 := of_f (fun u_h => c4168 u19 u_h u16); let u21 := R.transF1 (R.symm 3 14 a0) u9; let u22 := R.transF1 (R.symm 10 18 u20) u7; let u23 := R.transF1 (R.symm 10 18 u20) (R.symmF u3); let u24 := R.symm 19 0 (r4_2 hr4004 (R.symmF u12) (R.symmF a1) (R.symmF u1) (R.symmF u21) (R.symmF u7)); let u25 := r4_1 hr4001 u11 u22 u5 u23 (R.symmF u0); R.transC (R.symm 0 19 u24) u25 u10
  have c4225 : R.eq 0 14 = false → R.eq 3 14 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4072; let u1 := hm4146; let u2 := of_f (fun u_h => c4205 u_h a0 a1); let u3 := of_f (fun u_h => c4218 u_h a0 a2); R.transC (R.symm 0 9 u3) u2 u0
  have c4226 : R.eq 0 14 = true → R.eq 11 19 = false → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4051; let u2 := hm4099; let u3 := hm4106; let u4 := hm4113; let u5 := R.transF2 (R.symm 0 14 a0) u0; let u6 := r4_2 hr4036 u3 u5 u1 a1 (R.symmF u2); R.transC (R.symm 0 14 a0) u6 u4
  have c4227 : R.eq 3 14 = false → R.eq 11 19 = false → False := fun a0 a1 => let u0 := hm3996; let u1 := hm4006; let u2 := hm4013; let u3 := hm4016; let u4 := hm4024; let u5 := hm4029; let u6 := hm4039; let u7 := hm4051; let u8 := hm4063; let u9 := hm4075; let u10 := hm4088; let u11 := hm4092; let u12 := hm4099; let u13 := hm4106; let u14 := hm4108; let u15 := hm4123; let u16 := hm4125; let u17 := hm4126; let u18 := hm4135; let u19 := hm4146; let u20 := of_t (fun u_h => c4226 u_h a1); let u21 := of_f (fun u_h => c4225 u20 a0 u_h); let u22 := of_f (fun u_h => c4205 u_h u20 a0); let u23 := R.transF1 (R.symm 9 10 u21) u4; let u24 := R.transF2 (R.symm 9 10 u21) u3; let u25 := R.transF1 (R.symm 9 10 u21) u10; let u26 := R.transF1 (R.symm 0 13 u22) (R.symmF u11); let u27 := R.transF2 (R.symm 0 13 u22) (R.symmF u1); let u28 := R.symm 19 10 (r4_2 hr3993 (R.symmF u2) (R.symmF a1) u17 u25 (R.symmF u3)); let u29 := R.transF1 (R.symm 10 19 u28) u9; let u30 := R.transF2 (R.symm 10 19 u28) u12; let u31 := r4_1 hr4036 u13 u29 u7 a1 (R.symmF u12); let u32 := R.transF2 (R.symm 9 10 u21) u30; let u33 := of_f (fun u_h => c4187 u24 u_h u32); let u34 := R.transF1 (R.symm 0 20 u31) (R.symmF u27); let u35 := R.transF1 (R.symm 11 18 u33) u0; let u36 := R.transF1 u33 u8; let u37 := of_f (fun u_h => c4160 u35 u_h u34); let u38 := of_f (fun u_h => c4150 u_h u26 u36); let u39 := R.transF2 (R.symm 2 20 u37) (R.symmF u30); let u40 := R.transF1 (R.symm 1 11 u38) (R.symmF u5); c4155 u39 u23 u40
  have c4228 : R.eq 11 19 = false → False := fun a0 => let u0 := hm4048; let u1 := hm4051; let u2 := hm4060; let u3 := hm4074; let u4 := hm4075; let u5 := hm4086; let u6 := hm4093; let u7 := hm4099; let u8 := hm4103; let u9 := hm4106; let u10 := hm4125; let u11 := hm4128; let u12 := hm4139; let u13 := of_t (fun u_h => c4223 u_h); let u14 := of_f (fun u_h => c4227 u_h a0); let u15 := of_f (fun u_h => c4224 u14 u_h); let u16 := R.transF2 u14 u0; let u17 := R.transF2 (R.symm 3 14 u14) (R.symmF u3); let u18 := R.transF1 (R.symm 10 19 u15) u4; let u19 := R.transF2 (R.symm 10 19 u15) u7; let u20 := R.transF2 (R.symm 10 19 u15) (R.symmF u13); let u21 := r4_1 hr4036 u9 u18 u1 a0 (R.symmF u7); let u22 := r4_4 hr4073 (R.symmF u8) (R.symmF u18) (R.symmF a0) (R.symmF u12) u9; let u23 := of_f (fun u_h => c4168 u_h u20 u16); let u24 := R.transF1 (R.symm 0 20 u21) (R.symmF u12); let u25 := R.transF1 (R.symm 6 11 u22) (R.symmF u11); let u26 := R.transF2 (R.symm 6 11 u22) u5; let u27 := R.transF1 u23 u4; let u28 := R.transF2 (R.symm 9 10 u23) u19; let u29 := of_f (fun u_h => c4196 u_h u24 u28); let u30 := of_f (fun u_h => c4187 u25 u_h u28); let u31 := R.transF1 (R.symm 6 18 u29) (R.symmF u26); let u32 := R.transF1 u30 u0; let u33 := r4_4 hr4037 (R.symmF u10) (R.symmF u16) (R.symmF u31) u2 (R.symmF u3); let u34 := r4_4 hr4040 (R.symmF u6) u32 u17 u9 u5; R.transC u34 (R.symm 9 12 u33) u27
  exact let u0 := hm3999; let u1 := hm4010; let u2 := hm4035; let u3 := hm4048; let u4 := hm4091; let u5 := hm4099; let u6 := hm4105; let u7 := hm4113; let u8 := hm4123; let u9 := hm4146; let u10 := of_f (fun u_h => c4228 u_h); let u11 := of_f (fun u_h => c4222 u10 u_h); let u12 := R.transF1 (R.symm 11 19 u10) u4; let u13 := R.transF1 (R.symm 11 19 u10) (R.symmF u8); let u14 := R.transF2 (R.symm 3 19 u11) u5; let u15 := R.transF2 (R.symm 3 19 u11) (R.symmF u7); let u16 := R.symm 14 4 (r4_4 hr4005 (R.symmF u7) (R.symmF u13) (R.symmF u12) (R.symmF u9) (R.symmF u6)); let u17 := r4_1 hr3992 u0 (R.symmF u15) (R.symmF u1) (R.symmF u14) (R.symmF u3); R.transC u16 u17 u2

theorem bad24_101 : ¬ PathGood 2 4 (codeToTourney 7 1066532) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1066532 c
  have hm4005 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4028 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4127 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4015 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm4079 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4152 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm3996 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4007 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4165 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm4023 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm4072 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4089 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4017 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4054 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm3999 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4077 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm4082 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm4099 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4115 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4008 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4149 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4185 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm3997 : R.eq 10 20 = false := hm2_of hnomono 0 5 6 rfl
  have hm4132 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4014 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4022 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4030 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4102 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4133 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4076 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4148 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm4011 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4108 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4125 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4179 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4062 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4145 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4159 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4180 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm4013 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm4110 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4123 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4109 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4043 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4044 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4173 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hr4018 : R.eq 18 4 = false → R.eq 18 2 = false → R.eq 18 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 3 1 2 0 rfl
  have hr4021 : R.eq 5 9 = false → R.eq 5 6 = false → R.eq 5 10 = false → R.eq 9 6 = false → R.eq 9 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 2 3 4 0 5 rfl
  have hr4051 : R.eq 14 20 = false → R.eq 14 17 = false → R.eq 14 1 = false → R.eq 20 17 = false → R.eq 20 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 4 5 6 2 0 rfl
  have hr4066 : R.eq 10 13 = false → R.eq 10 9 = false → R.eq 10 7 = false → R.eq 13 9 = false → R.eq 13 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 0 5 3 4 1 rfl
  have hr4069 : R.eq 17 5 = false → R.eq 17 9 = false → R.eq 17 14 = false → R.eq 5 9 = false → R.eq 5 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 6 2 3 4 5 rfl
  have hr4094 : R.eq 7 0 = false → R.eq 7 10 = false → R.eq 7 13 = false → R.eq 0 10 = false → R.eq 0 13 = false → R.eq 10 13 = false → False := hr4_of hnorain 4 1 0 5 3 rfl
  have hr4177 : R.eq 20 17 = false → R.eq 20 5 = false → R.eq 20 9 = false → R.eq 17 5 = false → R.eq 17 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 5 6 2 3 4 rfl
  have hr4129 : R.eq 14 20 = false → R.eq 14 17 = false → R.eq 14 5 = false → R.eq 20 17 = false → R.eq 20 5 = false → R.eq 17 5 = false → False := hr4_of hnorain 4 5 6 2 3 rfl
  have hr4116 : R.eq 2 5 = false → R.eq 2 3 = false → R.eq 2 10 = false → R.eq 5 3 = false → R.eq 5 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 1 2 3 0 5 rfl
  have hr4124 : R.eq 20 18 = false → R.eq 20 9 = false → R.eq 20 7 = false → R.eq 18 9 = false → R.eq 18 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 5 6 3 4 1 rfl
  have hr4131 : R.eq 16 0 = false → R.eq 16 10 = false → R.eq 16 13 = false → R.eq 0 10 = false → R.eq 0 13 = false → R.eq 10 13 = false → False := hr4_of hnorain 6 1 0 5 3 rfl
  have hr4134 : R.eq 17 5 = false → R.eq 17 9 = false → R.eq 17 7 = false → R.eq 5 9 = false → R.eq 5 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 6 2 3 4 1 rfl
  have hr4139 : R.eq 4 0 = false → R.eq 4 10 = false → R.eq 4 20 = false → R.eq 0 10 = false → R.eq 0 20 = false → R.eq 10 20 = false → False := hr4_of hnorain 3 1 0 5 6 rfl
  have hr4140 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 3 4 2 0 rfl
  have hr4147 : R.eq 20 18 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 5 6 3 1 2 rfl
  have hr4154 : R.eq 20 19 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 5 6 4 2 3 rfl
  have hr4166 : R.eq 8 5 = false → R.eq 8 4 = false → R.eq 8 0 = false → R.eq 5 4 = false → R.eq 5 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 2 3 1 0 rfl
  have hr4168 : R.eq 20 18 = false → R.eq 20 9 = false → R.eq 20 8 = false → R.eq 18 9 = false → R.eq 18 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 5 6 3 4 2 rfl
  have hr4186 : R.eq 8 1 = false → R.eq 8 10 = false → R.eq 8 13 = false → R.eq 1 10 = false → R.eq 1 13 = false → R.eq 10 13 = false → False := hr4_of hnorain 4 2 0 5 3 rfl
  have hr4001 : R.eq 10 12 = false → R.eq 10 5 = false → R.eq 10 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 0 5 2 3 1 rfl
  have hr4002 : R.eq 9 14 = false → R.eq 9 11 = false → R.eq 9 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 3 4 5 1 0 rfl
  have c4191 : R.eq 1 4 = false → R.eq 1 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4028; let u2 := hm4127; hr4018 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4192 : R.eq 5 6 = false → R.eq 5 10 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4079; let u2 := hm4152; hr4021 u1 a0 a1 (R.symmF u2) a2 u0
  have c4211 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4007; let u2 := hm4165; hr4051 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4221 : R.eq 7 10 = false → R.eq 9 10 = false → R.eq 7 13 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4072; let u2 := hm4089; hr4066 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4224 : R.eq 5 14 = false → R.eq 9 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4054; let u2 := hm4079; hr4069 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4238 : R.eq 0 13 = false → R.eq 7 10 = false → R.eq 7 13 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4023; let u2 := hm4077; hr4094 (R.symmF u0) a1 a2 u2 a0 u1
  have c4253 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4017; let u2 := hm4054; let u3 := hm4079; let u4 := hm4165; let u5 := R.symm 17 9 (r4_4 hr4177 (R.symmF u4) (R.symmF a1) (R.symmF a2) (R.symmF u1) u3); let u6 := R.transF1 (R.symm 9 17 u5) (R.symmF u2); hr4129 u0 u6 (R.symmF a0) (R.symmF u4) (R.symmF a1) (R.symmF u1)
  have c4254 : R.eq 2 3 = false → R.eq 2 10 = false → R.eq 5 10 = false → False := fun a0 a1 a2 => let u0 := hm4082; let u1 := hm4099; let u2 := hm4115; hr4116 u2 a0 a1 (R.symmF u1) a2 u0
  have c4261 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4089; let u2 := hm4149; hr4124 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4264 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4079; let u1 := hm4165; let u2 := of_f (fun u_h => c4224 a0 u_h a2); let u3 := R.transF2 (R.symm 9 17 u2) u1; c4253 a0 a1 u3
  have c4266 : R.eq 0 13 = false → R.eq 10 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4077; let u2 := hm4185; hr4131 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c4267 : R.eq 5 7 = false → R.eq 7 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4079; let u2 := hm4089; hr4134 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u2)
  have c4271 : R.eq 0 20 = false → R.eq 4 10 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4077; let u2 := hm4132; hr4139 (R.symmF u2) a1 a2 u1 a0 u0
  have c4272 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4022; let u2 := hm4149; hr4140 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4278 : R.eq 2 18 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4008; let u2 := hm4028; hr4147 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4282 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4102; let u2 := hm4133; hr4154 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4292 : R.eq 0 5 = false → R.eq 0 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4076; let u2 := hm4132; hr4166 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4294 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4014; let u2 := hm4149; hr4168 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4302 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4079; let u2 := hm4165; hr4177 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4308 : R.eq 1 13 = false → R.eq 8 10 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4023; let u2 := hm4148; hr4186 (R.symmF u0) a1 a2 u2 a0 u1
  have c4312 : R.eq 9 20 = true → R.eq 13 20 = false → False := fun a0 _ => let u0 := hm3997; let u1 := hm4011; let u2 := hm4014; let u3 := hm4072; let u4 := hm4079; let u5 := hm4089; let u6 := hm4108; let u7 := hm4125; let u8 := hm4152; let u9 := hm4165; let u10 := hm4179; let u11 := R.transF2 (R.symm 9 20 a0) (R.symmF u0); let u12 := R.transF2 (R.symm 9 20 a0) (R.symmF u9); let u13 := R.transF1 (R.symm 9 20 a0) u2; let u14 := R.transF1 (R.symm 9 20 a0) u4; let u15 := of_f (fun u_h => c4282 u_h u14 u13); let u16 := R.transF2 (R.symm 5 19 u15) (R.symmF u7); let u17 := R.transF2 (R.symm 5 19 u15) (R.symmF u6); let u18 := R.transF2 (R.symm 5 19 u15) (R.symmF u1); let u19 := of_f (fun u_h => c4264 u16 u14 u_h); let u20 := of_f (fun u_h => c4192 u17 u_h u11); let u21 := of_f (fun u_h => c4267 u18 u_h u12); let u22 := R.transF1 (R.symm 14 17 u19) u10; let u23 := R.transF1 (R.symm 5 10 u20) (R.symmF u18); let u24 := of_f (fun u_h => c4221 u23 u11 u_h); R.transC (R.symm 7 13 u24) u21 u22
  have c4313 : R.eq 7 18 = true → R.eq 8 18 = true → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4022; let u2 := hm4028; let u3 := hm4062; let u4 := hm4076; let u5 := hm4077; let u6 := hm4127; let u7 := hm4145; let u8 := hm4148; let u9 := hm4159; let u10 := hm4180; let u11 := R.transF1 (R.symm 7 18 a0) u3; let u12 := R.transF1 (R.symm 8 18 a1) u1; let u13 := R.transF1 a1 u2; let u14 := R.transF1 (R.symm 7 18 a0) u0; let u15 := of_f (fun u_h => c4191 u_h u12 u11); let u16 := R.transF1 a1 u14; let u17 := R.transF2 u15 u8; let u18 := R.transF2 u15 u7; let u19 := of_f (fun u_h => c4292 u_h u16 u13); let u20 := R.symm 10 5 (r4_1 hr4001 u10 (R.symmF u17) (R.symmF u9) (R.symmF u18) (R.symmF u4)); R.transC u19 u20 u5
  have c4314 : R.eq 7 13 = false → R.eq 7 10 = false → False := fun a0 a1 => let u0 := hm4013; let u1 := hm4054; let u2 := hm4072; let u3 := hm4089; let u4 := hm4110; let u5 := hm4123; let u6 := hm4179; let u7 := of_f (fun u_h => c4238 u_h a1 a0); let u8 := of_f (fun u_h => c4221 a1 u_h a0); let u9 := R.transF2 (R.symm 0 13 u7) (R.symmF u2); let u10 := R.transF2 (R.symm 0 13 u7) u6; let u11 := R.transF2 (R.symm 9 10 u8) u0; hr4002 u1 u11 (R.symmF u9) (R.symmF u5) (R.symmF u10) (R.symmF u4)
  have c4315 : R.eq 7 20 = true → R.eq 13 20 = false → False := fun a0 a1 => let u0 := hm3997; let u1 := R.transF2 (R.symm 7 20 a0) (R.symmF u0); let u2 := of_f (fun u_h => c4314 u_h u1); R.transC (R.symm 7 13 u2) a0 a1
  have c4316 : R.eq 13 20 = false → False := fun a0 => let u0 := hm3997; let u1 := hm4022; let u2 := hm4030; let u3 := hm4054; let u4 := hm4149; let u5 := hm4165; let u6 := hm4179; let u7 := of_t (fun u_h => c4312 u_h a0); let u8 := of_t (fun u_h => c4315 u_h a0); let u9 := of_f (fun u_h => c4261 u_h u8 u7); let u10 := of_t (fun u_h => c4313 u9 u_h); let u11 := of_f (fun u_h => c4294 u10 u_h u7); let u12 := R.transF2 (R.symm 8 20 u11) (R.symmF a0); let u13 := R.transF1 (R.symm 8 20 u11) u1; let u14 := R.transF2 (R.symm 8 20 u11) (R.symmF u0); let u15 := R.transF1 (R.symm 8 20 u11) u2; let u16 := of_f (fun u_h => c4302 u15 u_h u7); let u17 := of_f (fun u_h => c4308 u_h u14 u12); let u18 := R.transF1 (R.symm 9 17 u16) (R.symmF u3); let u19 := R.transF2 (R.symm 1 13 u17) u6; c4211 u19 u13 u18
  have c4325 : R.eq 1 7 = false → R.eq 7 18 = true → False := fun a0 a1 => let u0 := hm4007; let u1 := hm4062; let u2 := hm4072; let u3 := hm4109; let u4 := hm4115; let u5 := hm4149; let u6 := of_f (fun u_h => c4316 u_h); let u7 := R.transF1 (R.symm 13 20 u6) u2; let u8 := R.transF1 (R.symm 13 20 u6) u3; let u9 := R.transF1 (R.symm 7 18 a1) a0; let u10 := of_t (fun u_h => c4313 a1 u_h); let u11 := R.transF1 (R.symm 7 18 a1) u1; let u12 := of_f (fun u_h => c4278 u11 u_h u8); let u13 := of_f (fun u_h => c4272 u_h u9 u10); let u14 := R.transF1 (R.symm 2 20 u12) (R.symmF u4); let u15 := R.transF2 u13 u0; c4302 u14 u15 u7
  have c4326 : R.eq 7 13 = false → False := fun a0 => let u0 := hm4072; let u1 := hm4148; let u2 := hm4149; let u3 := of_f (fun u_h => c4316 u_h); let u4 := R.transF1 (R.symm 13 20 u3) u0; let u5 := of_f (fun u_h => c4314 a0 u_h); let u6 := R.transF1 (R.symm 13 20 u3) a0; let u7 := R.transF1 u5 u1; let u8 := of_f (fun u_h => c4261 u_h u6 u4); c4325 u7 u8
  exact let u0 := hm3999; let u1 := hm4043; let u2 := hm4044; let u3 := hm4062; let u4 := hm4076; let u5 := hm4109; let u6 := hm4173; let u7 := hm4185; let u8 := of_f (fun u_h => c4316 u_h); let u9 := R.transF1 (R.symm 13 20 u8) u5; let u10 := R.transF2 (R.symm 13 20 u8) (R.symmF u6); let u11 := of_f (fun u_h => c4326 u_h); let u12 := R.transF1 (R.symm 7 13 u11) u0; let u13 := R.trans 7 13 20 u11 u8; let u14 := R.transF1 (R.symm 13 20 u8) u12; let u15 := of_f (fun u_h => c4266 u12 u_h u10); let u16 := R.transF1 (R.symm 7 20 u13) u3; let u17 := of_f (fun u_h => c4271 u14 u_h u9); let u18 := R.transF1 u15 u2; let u19 := of_f (fun u_h => c4278 u_h u16 u9); let u20 := R.transF1 (R.symm 4 10 u17) (R.symmF u4); let u21 := of_f (fun u_h => c4254 u_h u18 u20); R.transC (R.symm 2 3 u21) u19 u1

theorem bad24_102 : ¬ PathGood 2 4 (codeToTourney 7 1067553) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1067553 c
  have hm4008 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4046 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4099 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm3995 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4036 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4127 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4014 : R.eq 10 11 = false := R.symmF (hm2_of hnomono 1 5 0 rfl)
  have hm4094 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4141 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4076 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm4098 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4138 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm3999 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4059 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4153 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm4139 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4050 : R.eq 11 20 = false := hm2_of hnomono 1 5 6 rfl
  have hm4117 : R.eq 0 11 = false := hm2_of hnomono 0 1 5 rfl
  have hm4130 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4163 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4026 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4009 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4078 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4022 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4081 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4124 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4137 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4011 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4115 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4143 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4155 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4073 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4107 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4007 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4148 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4021 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4033 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4097 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4116 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hr4018 : R.eq 20 18 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 6 3 0 1 rfl
  have hr4040 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 11 = false → R.eq 8 2 = false → R.eq 8 11 = false → R.eq 2 11 = false → False := hr4_of hnorain 6 4 2 1 5 rfl
  have hr4056 : R.eq 9 7 = false → R.eq 9 11 = false → R.eq 9 10 = false → R.eq 7 11 = false → R.eq 7 10 = false → R.eq 11 10 = false → False := hr4_of hnorain 3 4 1 5 0 rfl
  have hr4082 : R.eq 14 12 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 5 2 0 1 rfl
  have hr4096 : R.eq 9 14 = false → R.eq 9 20 = false → R.eq 9 17 = false → R.eq 14 20 = false → R.eq 14 17 = false → R.eq 20 17 = false → False := hr4_of hnorain 3 4 5 6 2 rfl
  have hr4110 : R.eq 18 9 = false → R.eq 18 7 = false → R.eq 18 11 = false → R.eq 9 7 = false → R.eq 9 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 6 3 4 1 5 rfl
  have hr4134 : R.eq 3 0 = false → R.eq 3 11 = false → R.eq 3 20 = false → R.eq 0 11 = false → R.eq 0 20 = false → R.eq 11 20 = false → False := hr4_of hnorain 3 0 1 5 6 rfl
  have hr4136 : R.eq 14 13 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 4 5 3 0 1 rfl
  have hr4142 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr4161 : R.eq 9 14 = false → R.eq 9 10 = false → R.eq 9 0 = false → R.eq 14 10 = false → R.eq 14 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 3 4 5 0 1 rfl
  have hr4162 : R.eq 20 17 = false → R.eq 20 5 = false → R.eq 20 9 = false → R.eq 17 5 = false → R.eq 17 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 5 6 2 3 4 rfl
  have hr4005 : R.eq 19 14 = false → R.eq 19 10 = false → R.eq 19 0 = false → R.eq 14 10 = false → R.eq 14 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 6 4 5 0 1 rfl
  have hr4072 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 14 13 = false → R.eq 14 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 6 4 5 3 0 rfl
  have hr4075 : R.eq 19 6 = false → R.eq 19 0 = false → R.eq 19 11 = false → R.eq 6 0 = false → R.eq 6 11 = false → R.eq 0 11 = false → False := hr4_of hnorain 6 4 0 1 5 rfl
  have hr3993 : R.eq 19 7 = false → R.eq 19 11 = false → R.eq 19 10 = false → R.eq 7 11 = false → R.eq 7 10 = false → R.eq 11 10 = false → False := hr4_of hnorain 6 4 1 5 0 rfl
  have hr4034 : R.eq 0 11 = false → R.eq 0 20 = false → R.eq 0 19 = false → R.eq 11 20 = false → R.eq 11 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 0 1 5 6 4 rfl
  have hr4006 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 4 5 3 1 rfl
  have hr3992 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 20 18 = false → R.eq 20 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 4 5 6 3 0 rfl
  have c4169 : R.eq 0 18 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4046; let u2 := hm4099; hr4018 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4172 : R.eq 2 19 = false → R.eq 8 11 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4036; let u2 := hm4127; hr4040 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u0
  have c4181 : R.eq 7 10 = false → R.eq 9 10 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4094; let u2 := hm4141; hr4056 (R.symmF u1) a2 a1 u2 a0 (R.symmF u0)
  have c4196 : R.eq 0 12 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4076; let u1 := hm4098; let u2 := hm4138; hr4082 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4206 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4059; let u2 := hm4153; hr4096 u1 a2 a0 u0 a1 (R.symmF u2)
  have c4213 : R.eq 7 18 = false → R.eq 9 11 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm4094; let u1 := hm4139; let u2 := hm4141; hr4110 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4231 : R.eq 0 20 = false → R.eq 3 11 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4099; let u2 := hm4117; hr4134 (R.symmF u1) a1 a2 u2 a0 u0
  have c4233 : R.eq 0 13 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4099; let u1 := hm4130; let u2 := hm4163; hr4136 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4235 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4026; let u1 := hm4098; let u2 := hm4127; hr4142 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4248 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4059; let u2 := hm4078; hr4161 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4249 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4081; let u2 := hm4153; hr4162 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4254 : R.eq 11 19 = true → R.eq 3 19 = false → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4009; let u2 := hm4014; let u3 := hm4078; let u4 := hm4117; let u5 := hm4124; let u6 := hm4130; let u7 := hm4137; let u8 := hm4163; let u9 := R.transF1 (R.symm 11 19 a0) (R.symmF u7); let u10 := R.transF1 (R.symm 11 19 a0) u4; let u11 := R.transF1 a0 a1; let u12 := R.transF1 (R.symm 11 19 a0) u2; let u13 := R.symm 14 0 (r4_4 hr4005 (R.symmF u5) (R.symmF u12) (R.symmF u10) (R.symmF u1) (R.symmF u3)); let u14 := R.transF2 (R.symm 0 14 u13) u0; let u15 := R.symm 14 3 (r4_4 hr4072 (R.symmF u5) (R.symmF u9) (R.symmF a1) (R.symmF u8) (R.symmF u6)); let u16 := R.transF2 (R.symm 3 14 u15) u0; c4231 u14 u11 u16
  have c4255 : R.eq 18 19 = true → False := fun a0 => let u0 := hm4011; let u1 := hm4014; let u2 := hm4046; let u3 := hm4078; let u4 := hm4094; let u5 := hm4115; let u6 := hm4117; let u7 := hm4124; let u8 := hm4139; let u9 := hm4141; let u10 := hm4143; let u11 := hm4155; let u12 := R.transF1 (R.symm 18 19 a0) u2; let u13 := of_t (fun u_h => c4254 u_h u12); let u14 := R.transF1 a0 u0; let u15 := R.transF1 a0 u13; let u16 := of_f (fun u_h => c4213 u14 u_h u15); let u17 := R.transF1 (R.symm 9 11 u16) u10; let u18 := R.symm 19 0 (r4_1 hr4075 (R.symmF u5) (R.symmF u13) (R.symmF u11) u17 u6); let u19 := R.transF1 (R.symm 0 19 u18) (R.symmF u3); let u20 := R.transF2 (R.symm 0 19 u18) (R.symmF u7); let u21 := r4_4 hr3993 (R.symmF u0) (R.symmF u13) (R.symmF u19) u9 (R.symmF u1); let u22 := R.transF1 (R.symm 7 10 u21) (R.symmF u4); let u23 := of_f (fun u_h => c4248 u_h u20 u22); R.transC u23 u16 u6
  have c4256 : R.eq 0 14 = false → R.eq 3 14 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4073; let u1 := hm4163; let u2 := of_f (fun u_h => c4248 u_h a0 a2); let u3 := of_f (fun u_h => c4233 u_h a0 a1); R.transC (R.symm 0 9 u2) u3 u0
  have c4257 : R.eq 0 14 = true → R.eq 11 19 = false → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4050; let u2 := hm4107; let u3 := hm4117; let u4 := hm4124; let u5 := R.transF2 (R.symm 0 14 a0) u0; let u6 := r4_2 hr4034 u3 u5 u1 a1 (R.symmF u2); R.transC (R.symm 0 14 a0) u6 u4
  have c4258 : R.eq 10 19 = false → R.eq 11 19 = false → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4009; let u2 := hm4011; let u3 := hm4014; let u4 := hm4046; let u5 := hm4078; let u6 := hm4094; let u7 := hm4099; let u8 := hm4107; let u9 := hm4124; let u10 := hm4141; let u11 := of_t (fun u_h => c4255 u_h); let u12 := of_t (fun u_h => c4257 u_h a1); let u13 := R.symm 19 0 (r4_2 hr4005 (R.symmF u9) (R.symmF a0) (R.symmF u1) (R.symmF u12) (R.symmF u5)); let u14 := r4_4 hr3993 (R.symmF u2) (R.symmF a1) (R.symmF a0) u10 (R.symmF u3); let u15 := R.transF2 (R.symm 0 19 u13) u8; let u16 := R.transF2 (R.symm 0 19 u13) (R.symmF u11); let u17 := R.transF1 (R.symm 7 10 u14) (R.symmF u6); let u18 := of_f (fun u_h => c4169 u16 u15 u_h); let u19 := of_f (fun u_h => c4256 u12 u_h u17); R.transC (R.symm 3 14 u19) u18 u0
  have c4259 : R.eq 17 19 = false → R.eq 11 19 = false → False := fun a0 a1 => let u0 := hm4007; let u1 := hm4011; let u2 := hm4050; let u3 := hm4078; let u4 := hm4094; let u5 := hm4098; let u6 := hm4107; let u7 := hm4115; let u8 := hm4117; let u9 := hm4138; let u10 := hm4141; let u11 := hm4143; let u12 := hm4148; let u13 := hm4153; let u14 := hm4155; let u15 := of_f (fun u_h => c4258 u_h a1); let u16 := R.transF1 (R.symm 10 19 u15) u3; let u17 := R.transF2 (R.symm 10 19 u15) (R.symmF a0); let u18 := of_t (fun u_h => c4257 u_h a1); let u19 := R.transF2 (R.symm 10 19 u15) u6; let u20 := R.transF1 u15 u1; let u21 := r4_1 hr4034 u8 u16 u2 a1 (R.symmF u6); let u22 := r4_4 hr4075 (R.symmF u7) (R.symmF u16) (R.symmF a1) (R.symmF u14) u8; let u23 := R.transF1 (R.symm 6 11 u22) (R.symmF u11); let u24 := of_f (fun u_h => c4181 u20 u_h u23); let u25 := R.transF2 (R.symm 9 10 u24) u19; let u26 := R.transF2 (R.symm 9 10 u24) u17; let u27 := of_f (fun u_h => c4206 u26 u_h u25); let u28 := of_f (fun u_h => c4249 u_h u26 u25); let u29 := R.transF1 u27 u0; let u30 := R.trans 0 20 5 u21 (R.symm 5 20 u28); let u31 := of_f (fun u_h => c4196 u_h u18 u29); R.transC (R.symm 0 5 u30) u31 u12
  have c4260 : R.eq 11 19 = false → False := fun a0 => let u0 := hm4007; let u1 := hm4021; let u2 := hm4078; let u3 := hm4117; let u4 := hm4127; let u5 := of_f (fun u_h => c4259 u_h a0); let u6 := of_f (fun u_h => c4258 u_h a0); let u7 := R.transF1 (R.symm 17 19 u5) u0; let u8 := R.transF1 (R.symm 17 19 u5) u1; let u9 := R.transF1 (R.symm 10 19 u6) u2; let u10 := of_f (fun u_h => c4235 u_h u9 u7); let u11 := of_f (fun u_h => c4172 u8 u_h a0); R.transC u10 u11 u3
  exact let u0 := hm3999; let u1 := hm4008; let u2 := hm4033; let u3 := hm4046; let u4 := hm4097; let u5 := hm4107; let u6 := hm4116; let u7 := hm4124; let u8 := hm4137; let u9 := hm4163; let u10 := of_f (fun u_h => c4260 u_h); let u11 := of_f (fun u_h => c4254 u10 u_h); let u12 := R.transF1 (R.symm 11 19 u10) u4; let u13 := R.transF1 (R.symm 11 19 u10) (R.symmF u8); let u14 := R.transF2 (R.symm 3 19 u11) u5; let u15 := R.transF2 (R.symm 3 19 u11) (R.symmF u7); let u16 := R.symm 14 4 (r4_4 hr4006 (R.symmF u7) (R.symmF u13) (R.symmF u12) (R.symmF u9) (R.symmF u6)); let u17 := r4_1 hr3992 u0 (R.symmF u15) (R.symmF u1) (R.symmF u14) (R.symmF u3); R.transC u16 u17 u2

theorem bad24_103 : ¬ PathGood 2 4 (codeToTourney 7 1067554) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1067554 c
  have hm4042 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4084 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4103 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4033 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4114 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4120 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4002 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4027 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4163 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm4097 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4110 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4155 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4013 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4058 : R.eq 11 20 = false := hm2_of hnomono 1 5 6 rfl
  have hm4146 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4054 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4131 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4162 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4029 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4064 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4088 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4101 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4148 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4134 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4104 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4159 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm4180 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4024 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4016 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4081 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4137 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4143 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4151 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4003 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm4010 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4038 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4040 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4108 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4172 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm4068 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4121 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4133 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4175 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hr4051 : R.eq 8 5 = false → R.eq 8 4 = false → R.eq 8 11 = false → R.eq 5 4 = false → R.eq 5 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 4 2 3 1 5 rfl
  have hr4076 : R.eq 20 19 = false → R.eq 20 6 = false → R.eq 20 1 = false → R.eq 19 6 = false → R.eq 19 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 5 6 4 0 2 rfl
  have hr4099 : R.eq 14 20 = false → R.eq 14 17 = false → R.eq 14 2 = false → R.eq 20 17 = false → R.eq 20 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 4 5 6 2 1 rfl
  have hr4105 : R.eq 11 12 = false → R.eq 11 5 = false → R.eq 11 3 = false → R.eq 12 5 = false → R.eq 12 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 1 5 2 3 0 rfl
  have hr4106 : R.eq 11 20 = false → R.eq 11 18 = false → R.eq 11 9 = false → R.eq 20 18 = false → R.eq 20 9 = false → R.eq 18 9 = false → False := hr4_of hnorain 1 5 6 3 4 rfl
  have hr4111 : R.eq 18 3 = false → R.eq 18 1 = false → R.eq 18 2 = false → R.eq 3 1 = false → R.eq 3 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 6 3 0 2 1 rfl
  have hr4174 : R.eq 20 17 = false → R.eq 20 5 = false → R.eq 20 9 = false → R.eq 17 5 = false → R.eq 17 9 = false → R.eq 5 9 = false → False := hr4_of hnorain 5 6 2 3 4 rfl
  have hr4132 : R.eq 14 20 = false → R.eq 14 17 = false → R.eq 14 5 = false → R.eq 20 17 = false → R.eq 20 5 = false → R.eq 17 5 = false → False := hr4_of hnorain 4 5 6 2 3 rfl
  have hr4141 : R.eq 5 9 = false → R.eq 5 7 = false → R.eq 5 11 = false → R.eq 9 7 = false → R.eq 9 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 2 3 4 1 5 rfl
  have hr4152 : R.eq 20 19 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 5 6 4 2 3 rfl
  have hr4160 : R.eq 16 0 = false → R.eq 16 1 = false → R.eq 16 5 = false → R.eq 0 1 = false → R.eq 0 5 = false → R.eq 1 5 = false → False := hr4_of hnorain 6 1 0 2 3 rfl
  have hr4167 : R.eq 20 18 = false → R.eq 20 9 = false → R.eq 20 8 = false → R.eq 18 9 = false → R.eq 18 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 5 6 3 4 2 rfl
  have hr4025 : R.eq 11 13 = false → R.eq 11 3 = false → R.eq 11 1 = false → R.eq 13 3 = false → R.eq 13 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 1 5 3 0 2 rfl
  have hr4045 : R.eq 9 7 = false → R.eq 9 11 = false → R.eq 9 20 = false → R.eq 7 11 = false → R.eq 7 20 = false → R.eq 11 20 = false → False := hr4_of hnorain 3 4 1 5 6 rfl
  have hr4096 : R.eq 14 13 = false → R.eq 14 3 = false → R.eq 14 1 = false → R.eq 13 3 = false → R.eq 13 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 4 5 3 0 2 rfl
  have hr4063 : R.eq 14 13 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 5 3 1 0 rfl
  have c4199 : R.eq 4 8 = false → R.eq 5 11 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4042; let u1 := hm4084; let u2 := hm4103; hr4051 (R.symmF u0) (R.symmF a0) a2 (R.symmF u1) a1 u2
  have c4217 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4114; let u2 := hm4120; hr4076 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4231 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4027; let u2 := hm4163; hr4099 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4234 : R.eq 3 11 = false → R.eq 3 12 = false → R.eq 5 11 = false → False := fun a0 a1 a2 => let u0 := hm4097; let u1 := hm4110; let u2 := hm4155; hr4105 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4235 : R.eq 9 11 = false → R.eq 11 18 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4058; let u2 := hm4146; hr4106 u1 a1 (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u2)
  have c4238 : R.eq 1 18 = false → R.eq 2 3 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4054; let u1 := hm4131; let u2 := hm4162; hr4111 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4247 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4029; let u2 := hm4064; let u3 := hm4088; let u4 := hm4163; let u5 := R.symm 17 9 (r4_4 hr4174 (R.symmF u4) (R.symmF a1) (R.symmF a2) (R.symmF u1) u3); let u6 := R.transF1 (R.symm 9 17 u5) (R.symmF u2); hr4132 u0 u6 (R.symmF a0) (R.symmF u4) (R.symmF a1) (R.symmF u1)
  have c4260 : R.eq 5 7 = false → R.eq 5 11 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4101; let u2 := hm4148; hr4141 u0 a0 a1 (R.symmF u1) a2 u2
  have c4266 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4042; let u1 := hm4114; let u2 := hm4134; hr4152 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4272 : R.eq 0 5 = false → R.eq 1 16 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm4104; let u1 := hm4159; let u2 := hm4180; hr4160 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c4277 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4024; let u2 := hm4146; hr4167 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4283 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4029; let u1 := hm4088; let u2 := hm4163; hr4174 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4291 : R.eq 9 20 = true → False := fun a0 => let u0 := hm4016; let u1 := hm4024; let u2 := hm4058; let u3 := hm4081; let u4 := hm4088; let u5 := hm4110; let u6 := hm4114; let u7 := hm4120; let u8 := hm4137; let u9 := hm4143; let u10 := hm4148; let u11 := hm4151; let u12 := hm4159; let u13 := hm4162; let u14 := R.transF1 (R.symm 9 20 a0) u11; let u15 := R.transF1 (R.symm 9 20 a0) (R.symmF u3); let u16 := R.transF1 (R.symm 9 20 a0) u1; let u17 := R.transF2 (R.symm 9 20 a0) (R.symmF u2); let u18 := R.transF1 (R.symm 9 20 a0) u4; let u19 := of_f (fun u_h => c4266 u_h u18 u16); let u20 := R.transF1 (R.symm 5 19 u19) u12; let u21 := R.transF2 (R.symm 5 19 u19) (R.symmF u0); let u22 := of_f (fun u_h => c4260 u21 u_h u17); let u23 := of_f (fun u_h => c4217 u20 u_h u14); let u24 := R.transF1 (R.symm 5 11 u22) u12; let u25 := R.transF1 (R.symm 5 11 u22) u5; let u26 := R.transF2 (R.symm 1 20 u23) (R.symmF u15); hr4025 u9 (R.symmF u25) (R.symmF u24) (R.symmF u8) (R.symmF u26) (R.symmF u13)
  have c4292 : R.eq 9 11 = true → R.eq 4 8 = false → False := fun a0 a1 => let u0 := hm4024; let u1 := hm4084; let u2 := hm4088; let u3 := hm4103; let u4 := R.transF1 (R.symm 9 11 a0) u2; let u5 := R.transF1 (R.symm 9 11 a0) u0; c4199 a1 u4 u5
  have c4293 : R.eq 8 18 = true → False := fun a0 => let u0 := hm4003; let u1 := hm4010; let u2 := hm4038; let u3 := hm4040; let u4 := hm4042; let u5 := hm4054; let u6 := hm4058; let u7 := hm4101; let u8 := hm4108; let u9 := hm4110; let u10 := hm4131; let u11 := hm4146; let u12 := hm4148; let u13 := hm4155; let u14 := hm4162; let u15 := hm4172; let u16 := hm4180; let u17 := of_t (fun u_h => c4291 u_h); let u18 := R.transF1 (R.symm 8 18 a0) u4; let u19 := R.transF1 a0 u2; let u20 := R.transF1 (R.symm 8 18 a0) u3; let u21 := of_t (fun u_h => c4292 u_h u19); let u22 := r4_4 hr4045 (R.symmF u7) u21 u17 u12 u6; let u23 := of_f (fun u_h => c4235 u21 u_h u17); let u24 := R.transF2 (R.symm 7 20 u22) (R.symmF u15); let u25 := R.transF1 u23 u5; let u26 := R.transF1 (R.symm 11 18 u23) (R.symmF u0); let u27 := R.transF1 u23 u18; let u28 := of_f (fun u_h => c4234 u25 u_h u27); let u29 := of_f (fun u_h => c4260 u_h u27 u21); let u30 := R.transF1 u28 u8; let u31 := R.transF1 u29 u1; let u32 := R.transF2 (R.symm 5 7 u29) u24; let u33 := of_f (fun u_h => c4238 u_h u30 u20); let u34 := of_f (fun u_h => c4272 u31 u_h u32); R.transC (R.symm 1 16 u34) u33 u26
  exact let u0 := hm4040; let u1 := hm4042; let u2 := hm4064; let u3 := hm4068; let u4 := hm4084; let u5 := hm4104; let u6 := hm4110; let u7 := hm4121; let u8 := hm4133; let u9 := hm4137; let u10 := hm4159; let u11 := hm4162; let u12 := hm4163; let u13 := hm4175; let u14 := of_t (fun u_h => c4291 u_h); let u15 := of_t (fun u_h => c4293 u_h); let u16 := of_f (fun u_h => c4277 u15 u_h u14); let u17 := R.transF1 (R.symm 8 20 u16) u0; let u18 := R.transF1 (R.symm 8 20 u16) u1; let u19 := of_f (fun u_h => c4283 u18 u_h u14); let u20 := of_f (fun u_h => c4247 u_h u18 u14); let u21 := R.transF1 (R.symm 9 17 u19) (R.symmF u2); let u22 := R.transF1 (R.symm 5 14 u20) u10; let u23 := R.transF1 (R.symm 5 14 u20) u6; let u24 := R.transF1 (R.symm 5 14 u20) u4; let u25 := of_f (fun u_h => c4231 u_h u17 u21); let u26 := R.symm 13 1 (r4_4 hr4096 (R.symmF u13) (R.symmF u23) (R.symmF u22) (R.symmF u9) (R.symmF u11)); let u27 := R.transF1 (R.symm 2 14 u25) u3; let u28 := R.transF1 (R.symm 1 13 u26) u5; hr4063 (R.symmF u13) (R.symmF u24) (R.symmF u27) (R.symmF u7) (R.symmF u28) (R.symmF u8)

theorem bad24_104 : ¬ PathGood 2 4 (codeToTourney 7 1100320) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1100320 c
  have hm4040 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4140 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4168 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4021 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4078 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4123 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm4026 : R.eq 10 11 = false := R.symmF (hm2_of hnomono 1 5 0 rfl)
  have hm4127 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4048 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4053 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4033 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4109 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm4120 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4018 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4035 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4174 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4012 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4023 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4032 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4081 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4207 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm4070 : R.eq 11 20 = false := hm2_of hnomono 1 5 6 rfl
  have hm4001 : R.eq 15 17 = false := hm2_of hnomono 0 6 2 rfl
  have hm4103 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4192 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4160 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4221 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4065 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4099 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4150 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4187 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4190 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4106 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4149 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4194 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4004 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4020 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4019 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4024 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4051 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4167 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4196 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4117 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4188 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4200 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hr4124 : R.eq 20 19 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 5 6 4 2 0 rfl
  have hr4125 : R.eq 9 14 = false → R.eq 9 10 = false → R.eq 9 15 = false → R.eq 14 10 = false → R.eq 14 15 = false → R.eq 10 15 = false → False := hr4_of hnorain 3 4 5 0 6 rfl
  have hr4130 : R.eq 4 11 = false → R.eq 4 10 = false → R.eq 4 15 = false → R.eq 11 10 = false → R.eq 11 15 = false → R.eq 10 15 = false → False := hr4_of hnorain 3 1 5 0 6 rfl
  have hr4159 : R.eq 15 18 = false → R.eq 15 4 = false → R.eq 15 11 = false → R.eq 18 4 = false → R.eq 18 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 0 6 3 1 5 rfl
  have hr4172 : R.eq 17 5 = false → R.eq 17 9 = false → R.eq 17 7 = false → R.eq 5 9 = false → R.eq 5 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 6 2 3 4 1 rfl
  have hr4173 : R.eq 13 3 = false → R.eq 13 15 = false → R.eq 13 19 = false → R.eq 3 15 = false → R.eq 3 19 = false → R.eq 15 19 = false → False := hr4_of hnorain 5 3 0 6 4 rfl
  have hr4176 : R.eq 20 19 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 6 4 1 0 rfl
  have hr4179 : R.eq 20 17 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 6 2 1 0 rfl
  have hr4198 : R.eq 4 11 = false → R.eq 4 20 = false → R.eq 4 19 = false → R.eq 11 20 = false → R.eq 11 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 3 1 5 6 4 rfl
  have hr4211 : R.eq 15 17 = false → R.eq 15 5 = false → R.eq 15 4 = false → R.eq 17 5 = false → R.eq 17 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 0 6 2 3 1 rfl
  have hr4219 : R.eq 15 19 = false → R.eq 15 7 = false → R.eq 15 11 = false → R.eq 19 7 = false → R.eq 19 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 0 6 4 1 5 rfl
  have hr4225 : R.eq 15 19 = false → R.eq 15 14 = false → R.eq 15 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 0 6 4 5 3 rfl
  have hr4015 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 4 5 3 1 rfl
  have hr4054 : R.eq 13 9 = false → R.eq 13 6 = false → R.eq 13 15 = false → R.eq 9 6 = false → R.eq 9 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 5 3 4 0 6 rfl
  have hr3994 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 20 18 = false → R.eq 20 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 4 5 6 3 0 rfl
  have hr4076 : R.eq 14 13 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 5 3 1 0 rfl
  have hr3992 : R.eq 4 11 = false → R.eq 4 20 = false → R.eq 4 17 = false → R.eq 11 20 = false → R.eq 11 17 = false → R.eq 20 17 = false → False := hr4_of hnorain 3 1 5 6 2 rfl
  have hr4062 : R.eq 7 11 = false → R.eq 7 12 = false → R.eq 7 1 = false → R.eq 11 12 = false → R.eq 11 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 4 1 5 2 0 rfl
  have c4289 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4040; let u1 := hm4140; let u2 := hm4168; hr4124 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4290 : R.eq 9 10 = false → R.eq 9 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4078; let u2 := hm4123; hr4125 u1 a0 a1 (R.symmF u0) a2 u2
  have c4294 : R.eq 4 10 = false → R.eq 4 15 = false → R.eq 11 15 = false → False := fun a0 a1 a2 => let u0 := hm4026; let u1 := hm4123; let u2 := hm4127; hr4130 u2 a0 a1 (R.symmF u0) a2 u1
  have c4318 : R.eq 4 15 = false → R.eq 11 15 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm4048; let u1 := hm4053; let u2 := hm4127; hr4159 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4328 : R.eq 5 7 = false → R.eq 7 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4109; let u2 := hm4120; hr4172 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u2)
  have c4329 : R.eq 3 19 = false → R.eq 13 15 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4035; let u2 := hm4174; hr4173 (R.symmF u2) a1 a2 u0 a0 u1
  have c4331 : R.eq 0 19 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4023; let u2 := hm4140; hr4176 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4334 : R.eq 0 17 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4081; let u2 := hm4207; hr4179 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4347 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4070; let u1 := hm4127; let u2 := hm4140; hr4198 u1 a1 a0 u0 a2 (R.symmF u2)
  have c4358 : R.eq 4 15 = false → R.eq 5 15 = false → R.eq 4 17 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4033; let u2 := hm4103; hr4211 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4365 : R.eq 7 15 = false → R.eq 11 15 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4035; let u2 := hm4192; hr4219 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4370 : R.eq 13 15 = false → R.eq 14 15 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4160; let u2 := hm4221; hr4225 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4372 : R.eq 13 19 = false → R.eq 18 19 = true → False := fun a0 a1 => let u0 := hm4021; let u1 := hm4065; let u2 := hm4099; let u3 := hm4150; let u4 := hm4160; let u5 := hm4174; let u6 := hm4187; let u7 := hm4190; let u8 := hm4221; let u9 := R.transF1 (R.symm 18 19 a1) u1; let u10 := of_f (fun u_h => c4329 u9 u_h a0); let u11 := R.transF1 (R.symm 13 15 u10) u3; let u12 := R.transF1 (R.symm 13 15 u10) (R.symmF u8); let u13 := R.transF1 (R.symm 13 15 u10) u6; let u14 := R.transF1 (R.symm 13 15 u10) u2; let u15 := of_f (fun u_h => c4294 u_h u11 u13); let u16 := of_f (fun u_h => c4290 u_h u14 u12); let u17 := R.transF2 (R.symm 4 10 u15) u0; let u18 := R.trans 4 10 9 u15 (R.symm 9 10 u16); let u19 := R.symm 19 4 (r4_2 hr4015 (R.symmF u4) (R.symmF a0) (R.symmF u8) (R.symmF u17) (R.symmF u3)); let u20 := R.trans 9 4 19 (R.symm 4 9 u18) u19; R.transC u20 (R.symm 18 19 a1) u7
  have c4373 : R.eq 18 19 = true → False := fun a0 => let u0 := hm4035; let u1 := hm4099; let u2 := hm4106; let u3 := hm4109; let u4 := hm4120; let u5 := hm4127; let u6 := hm4149; let u7 := hm4150; let u8 := hm4187; let u9 := hm4194; let u10 := hm4207; let u11 := of_f (fun u_h => c4372 u_h a0); let u12 := R.transF1 u11 u6; let u13 := R.transF2 (R.symm 13 19 u11) (R.symmF u0); let u14 := R.transF1 (R.symm 13 19 u11) u7; let u15 := R.transF1 (R.symm 13 19 u11) u8; let u16 := r4_4 hr4054 (R.symmF u1) (R.symmF u12) u13 (R.symmF u9) u2; let u17 := of_f (fun u_h => c4347 u14 u_h u15); let u18 := R.transF1 (R.symm 9 15 u16) u4; let u19 := R.transF1 (R.symm 9 15 u16) u3; let u20 := R.transF2 (R.symm 4 20 u17) (R.symmF u10); let u21 := of_f (fun u_h => c4365 u18 u_h u15); let u22 := of_f (fun u_h => c4358 u_h u19 u20); R.transC u22 (R.symm 11 15 u21) u5
  have c4374 : R.eq 13 19 = true → False := fun a0 => let u0 := hm4035; let u1 := hm4099; let u2 := hm4106; let u3 := hm4109; let u4 := hm4120; let u5 := hm4127; let u6 := hm4149; let u7 := hm4150; let u8 := hm4187; let u9 := hm4194; let u10 := hm4207; let u11 := R.transF1 a0 u6; let u12 := R.transF2 (R.symm 13 19 a0) (R.symmF u0); let u13 := R.transF1 (R.symm 13 19 a0) u7; let u14 := R.transF1 (R.symm 13 19 a0) u8; let u15 := r4_4 hr4054 (R.symmF u1) (R.symmF u11) u12 (R.symmF u9) u2; let u16 := of_f (fun u_h => c4347 u13 u_h u14); let u17 := R.transF1 (R.symm 9 15 u15) u4; let u18 := of_f (fun u_h => c4365 u17 u_h u14); let u19 := R.transF1 (R.symm 9 15 u15) u3; let u20 := R.transF2 (R.symm 4 20 u16) (R.symmF u10); let u21 := R.transF1 (R.symm 11 15 u18) u5; c4358 u21 u19 u20
  have c4375 : R.eq 13 15 = false → False := fun a0 => let u0 := hm4004; let u1 := hm4018; let u2 := hm4020; let u3 := hm4053; let u4 := hm4065; let u5 := hm4140; let u6 := hm4174; let u7 := of_t (fun u_h => c4374 u_h); let u8 := of_f (fun u_h => c4370 a0 u_h u7); let u9 := of_f (fun u_h => c4329 u_h a0 u7); let u10 := R.transF1 u8 u1; let u11 := R.transF2 (R.symm 14 15 u8) u3; let u12 := R.transF2 (R.symm 3 19 u9) u5; hr3994 u0 u11 (R.symmF u10) (R.symmF u2) (R.symmF u12) (R.symmF u4)
  have c4462 : R.eq 17 19 = true → False := fun a0 => let u0 := hm4004; let u1 := hm4019; let u2 := hm4021; let u3 := hm4024; let u4 := hm4051; let u5 := hm4140; let u6 := hm4150; let u7 := hm4160; let u8 := hm4167; let u9 := hm4168; let u10 := hm4187; let u11 := hm4196; let u12 := hm4207; let u13 := hm4221; let u14 := of_t (fun u_h => c4373 u_h); let u15 := of_t (fun u_h => c4374 u_h); let u16 := of_f (fun u_h => c4375 u_h); let u17 := R.transF1 u16 u11; let u18 := R.transF1 (R.symm 13 15 u16) u6; let u19 := R.transF1 (R.symm 13 15 u16) u10; let u20 := of_f (fun u_h => c4294 u_h u18 u19); let u21 := of_f (fun u_h => c4318 u18 u19 u_h); let u22 := R.transF2 (R.symm 4 10 u20) u2; let u23 := R.transF2 (R.symm 11 18 u21) u14; let u24 := R.symm 19 4 (r4_2 hr4015 (R.symmF u7) (R.symmF u15) (R.symmF u13) (R.symmF u22) (R.symmF u6)); let u25 := R.symm 14 0 (r4_2 hr4076 (R.symmF u13) (R.symmF u22) (R.symmF u6) (R.symmF u17) (R.symmF u8)); let u26 := of_f (fun u_h => c4365 u_h u19 u23); let u27 := R.transF1 (R.symm 4 19 u24) u8; let u28 := R.transF2 (R.symm 0 14 u25) u0; let u29 := R.transF1 u26 u3; let u30 := of_f (fun u_h => c4331 u27 u28 u_h); let u31 := R.transF1 (R.symm 7 20 u30) u29; let u32 := R.transF1 a0 u27; let u33 := R.transF1 (R.symm 17 19 a0) u1; let u34 := of_f (fun u_h => c4334 u32 u28 u_h); let u35 := of_f (fun u_h => c4289 u33 u31 u_h); R.transC u34 (R.symm 8 20 u35) u4
  exact let u0 := hm4001; let u1 := hm4019; let u2 := hm4021; let u3 := hm4024; let u4 := hm4070; let u5 := hm4099; let u6 := hm4117; let u7 := hm4127; let u8 := hm4140; let u9 := hm4150; let u10 := hm4160; let u11 := hm4187; let u12 := hm4188; let u13 := hm4192; let u14 := hm4200; let u15 := hm4207; let u16 := hm4221; let u17 := of_t (fun u_h => c4373 u_h); let u18 := of_t (fun u_h => c4374 u_h); let u19 := of_f (fun u_h => c4375 u_h); let u20 := R.transF1 (R.symm 13 15 u19) u9; let u21 := R.transF1 (R.symm 13 15 u19) (R.symmF u16); let u22 := R.transF1 (R.symm 13 15 u19) u11; let u23 := R.transF1 (R.symm 13 15 u19) u5; let u24 := of_f (fun u_h => c4294 u_h u20 u22); let u25 := of_f (fun u_h => c4318 u20 u22 u_h); let u26 := of_f (fun u_h => c4290 u_h u23 u21); let u27 := R.transF2 (R.symm 4 10 u24) u2; let u28 := R.transF2 (R.symm 11 18 u25) u17; let u29 := R.trans 4 10 9 u24 (R.symm 9 10 u26); let u30 := R.symm 19 4 (r4_2 hr4015 (R.symmF u10) (R.symmF u18) (R.symmF u16) (R.symmF u27) (R.symmF u9)); let u31 := of_f (fun u_h => c4365 u_h u22 u28); let u32 := R.transF2 (R.symm 4 19 u30) u8; let u33 := R.trans 9 4 19 (R.symm 4 9 u29) u30; let u34 := R.transF1 u31 u3; let u35 := R.transF2 (R.symm 7 15 u31) u0; let u36 := of_t (fun u_h => c4462 u_h); let u37 := R.transF2 (R.symm 4 19 u30) (R.symmF u36); let u38 := R.transF2 (R.symm 9 19 u33) (R.symmF u36); let u39 := r4_4 hr3992 u7 u32 u37 u4 (R.symmF u15); let u40 := of_f (fun u_h => c4328 u_h u35 u38); let u41 := R.transF1 u39 u1; let u42 := R.transF2 u40 u14; hr4062 u13 u42 (R.symmF u34) u6 (R.symmF u41) (R.symmF u12)

theorem bad24_105 : ¬ PathGood 2 4 (codeToTourney 7 1069573) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1069573 c
  have hm4011 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4055 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4077 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm4022 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4033 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4115 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4069 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm4102 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4004 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4090 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4140 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4051 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4084 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4039 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4053 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4076 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4008 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4002 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4098 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4070 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm3994 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4096 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4031 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4026 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4075 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4007 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4127 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm3997 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4054 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4073 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4120 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4088 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4099 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4117 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4130 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4104 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4058 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4091 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hr4029 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 12 = false → R.eq 7 2 = false → R.eq 7 12 = false → R.eq 2 12 = false → False := hr4_of hnorain 6 4 1 2 5 rfl
  have hr4030 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4049 : R.eq 19 8 = false → R.eq 19 12 = false → R.eq 19 11 = false → R.eq 8 12 = false → R.eq 8 11 = false → R.eq 12 11 = false → False := hr4_of hnorain 6 4 2 5 1 rfl
  have hr4061 : R.eq 14 13 = false → R.eq 14 4 = false → R.eq 14 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 4 5 3 1 2 rfl
  have hr4071 : R.eq 2 12 = false → R.eq 2 20 = false → R.eq 2 19 = false → R.eq 12 20 = false → R.eq 12 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 1 2 5 6 4 rfl
  have hr4083 : R.eq 18 3 = false → R.eq 18 0 = false → R.eq 18 2 = false → R.eq 3 0 = false → R.eq 3 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 6 3 0 1 2 rfl
  have hr4085 : R.eq 2 12 = false → R.eq 2 20 = false → R.eq 2 18 = false → R.eq 12 20 = false → R.eq 12 18 = false → R.eq 20 18 = false → False := hr4_of hnorain 1 2 5 6 3 rfl
  have hr4086 : R.eq 9 8 = false → R.eq 9 12 = false → R.eq 9 11 = false → R.eq 8 12 = false → R.eq 8 11 = false → R.eq 12 11 = false → False := hr4_of hnorain 3 4 2 5 1 rfl
  have hr4089 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 6 4 5 3 2 rfl
  have hr4097 : R.eq 20 18 = false → R.eq 20 9 = false → R.eq 20 7 = false → R.eq 18 9 = false → R.eq 18 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 5 6 3 4 1 rfl
  have hr4108 : R.eq 19 14 = false → R.eq 19 11 = false → R.eq 19 2 = false → R.eq 14 11 = false → R.eq 14 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 6 4 5 1 2 rfl
  have hr4114 : R.eq 20 18 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 5 6 3 1 2 rfl
  have hr4116 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr4121 : R.eq 20 17 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 6 2 0 1 rfl
  have hr4000 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 4 5 3 1 rfl
  have hr4037 : R.eq 18 9 = false → R.eq 18 6 = false → R.eq 18 0 = false → R.eq 9 6 = false → R.eq 9 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 3 4 0 1 rfl
  have hr4025 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 5 3 4 1 2 rfl
  have c4147 : R.eq 2 19 = false → R.eq 7 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4055; let u2 := hm4077; hr4029 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c4148 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4033; let u2 := hm4115; hr4030 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4158 : R.eq 8 11 = false → R.eq 11 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4069; let u2 := hm4102; hr4049 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c4163 : R.eq 2 13 = false → R.eq 2 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4090; let u2 := hm4140; hr4061 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4168 : R.eq 2 19 = false → R.eq 2 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4051; let u1 := hm4077; let u2 := hm4084; hr4071 u1 a1 a0 u0 a2 (R.symmF u2)
  have c4176 : R.eq 0 18 = false → R.eq 2 3 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4053; let u2 := hm4076; hr4083 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4177 : R.eq 2 18 = false → R.eq 2 20 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4051; let u2 := hm4077; hr4085 u2 a1 a0 u1 a2 (R.symmF u0)
  have c4178 : R.eq 8 11 = false → R.eq 9 11 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4033; let u2 := hm4069; hr4086 (R.symmF u0) a2 a1 u1 a0 (R.symmF u2)
  have c4180 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4098; let u2 := hm4140; hr4089 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4185 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4070; let u2 := hm4115; hr4097 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4192 : R.eq 2 14 = false → R.eq 2 19 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4096; let u2 := hm4098; hr4108 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4198 : R.eq 2 18 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4008; let u2 := hm4031; hr4114 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4199 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4026; let u1 := hm4075; let u2 := hm4102; hr4116 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4201 : R.eq 0 17 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4075; let u2 := hm4127; hr4121 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4218 : R.eq 12 19 = true → R.eq 9 19 = false → False := fun a0 _ => let u0 := hm3997; let u1 := hm4054; let u2 := hm4069; let u3 := hm4073; let u4 := hm4077; let u5 := hm4084; let u6 := hm4090; let u7 := hm4098; let u8 := hm4120; let u9 := hm4140; let u10 := R.transF1 (R.symm 12 19 a0) (R.symmF u3); let u11 := R.transF1 (R.symm 12 19 a0) u4; let u12 := R.transF1 (R.symm 12 19 a0) u2; let u13 := R.transF1 (R.symm 12 19 a0) u8; let u14 := of_f (fun u_h => c4180 u_h u13 u10); let u15 := of_f (fun u_h => c4192 u_h u11 u12); let u16 := R.transF2 u14 u1; let u17 := R.transF2 (R.symm 2 14 u15) u0; let u18 := R.transF2 (R.symm 2 14 u15) u16; let u19 := of_f (fun u_h => c4198 u18 u17 u_h); let u20 := R.transF2 (R.symm 4 20 u19) (R.symmF u0); let u21 := R.transF2 (R.symm 4 20 u19) (R.symmF u5); hr4000 (R.symmF u7) (R.symmF u10) (R.symmF u21) (R.symmF u9) (R.symmF u20) (R.symmF u6)
  have c4219 : R.eq 18 19 = true → False := fun a0 => let u0 := hm4022; let u1 := hm4033; let u2 := hm4053; let u3 := hm4055; let u4 := hm4070; let u5 := hm4077; let u6 := hm4088; let u7 := hm4099; let u8 := hm4102; let u9 := hm4115; let u10 := hm4117; let u11 := hm4130; let u12 := R.transF1 a0 u6; let u13 := R.transF1 (R.symm 18 19 a0) u9; let u14 := R.transF1 a0 u8; let u15 := of_t (fun u_h => c4218 u_h u13); let u16 := R.transF1 a0 u15; let u17 := of_f (fun u_h => c4148 u14 u_h u16); let u18 := R.transF1 (R.symm 9 12 u17) u4; let u19 := of_f (fun u_h => c4147 u_h u18 u15); let u20 := R.transF1 (R.symm 2 19 u19) u2; let u21 := R.transF1 (R.symm 2 19 u19) u7; let u22 := of_f (fun u_h => c4199 u_h u20 u21); let u23 := R.transF2 (R.symm 0 8 u22) u14; let u24 := R.transF2 (R.symm 0 8 u22) u0; hr4037 (R.symmF u9) (R.symmF u12) (R.symmF u23) (R.symmF u10) (R.symmF u24) (R.symmF u11)
  have c4220 : R.eq 2 19 = true → R.eq 8 11 = true → False := fun a0 _ => let u0 := hm3997; let u1 := hm4033; let u2 := hm4053; let u3 := hm4084; let u4 := hm4090; let u5 := hm4098; let u6 := hm4099; let u7 := hm4104; let u8 := hm4140; let u9 := of_t (fun u_h => c4219 u_h); let u10 := R.transF1 (R.symm 2 19 a0) u2; let u11 := R.transF1 (R.symm 2 19 a0) u6; let u12 := R.transF2 (R.symm 2 19 a0) u3; let u13 := R.transF2 (R.symm 2 19 a0) (R.symmF u5); let u14 := R.transF2 (R.symm 2 19 a0) (R.symmF u9); let u15 := of_f (fun u_h => c4177 u14 u12 u_h); let u16 := of_f (fun u_h => c4199 u_h u10 u11); let u17 := of_f (fun u_h => c4198 u14 u12 u_h); let u18 := R.transF1 (R.symm 12 18 u15) u1; let u19 := R.transF2 (R.symm 0 8 u16) u18; let u20 := of_f (fun u_h => c4176 u19 u_h u14); let u21 := R.transF2 (R.symm 2 3 u20) u7; let u22 := R.transF2 (R.symm 4 20 u17) (R.symmF u0); c4163 u21 u13 u22
  have c4221 : R.eq 11 19 = false → R.eq 12 19 = false → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4069; let u2 := hm4077; let u3 := hm4084; let u4 := hm4102; let u5 := of_f (fun u_h => c4158 u_h a0 a1); let u6 := of_t (fun u_h => c4220 u_h u5); let u7 := of_f (fun u_h => c4168 u6 u_h a1); let u8 := of_f (fun u_h => c4192 u_h u6 a0); R.transC (R.symm 2 14 u8) u7 u0
  have c4222 : R.eq 12 19 = false → False := fun a0 => let u0 := hm3994; let u1 := hm4008; let u2 := hm4051; let u3 := hm4053; let u4 := hm4055; let u5 := hm4058; let u6 := hm4070; let u7 := hm4073; let u8 := hm4077; let u9 := hm4084; let u10 := hm4091; let u11 := hm4099; let u12 := hm4102; let u13 := hm4104; let u14 := hm4115; let u15 := hm4127; let u16 := of_f (fun u_h => c4221 u_h a0); let u17 := R.transF2 (R.symm 11 19 u16) u9; let u18 := R.transF1 u16 u12; let u19 := R.transF1 (R.symm 11 19 u16) u0; let u20 := of_f (fun u_h => c4147 u19 u_h a0); let u21 := of_f (fun u_h => c4168 u19 u_h a0); let u22 := R.transF2 (R.symm 7 12 u20) u2; let u23 := R.transF2 (R.symm 7 12 u20) u7; let u24 := R.transF1 (R.symm 7 12 u20) (R.symmF u6); let u25 := R.transF2 (R.symm 7 12 u20) u10; let u26 := R.transF1 (R.symm 2 20 u21) u3; let u27 := R.transF1 (R.symm 2 20 u21) u11; let u28 := R.transF2 (R.symm 2 20 u21) (R.symmF u1); let u29 := of_f (fun u_h => c4178 u18 u_h u24); let u30 := of_f (fun u_h => c4201 u_h u26 u27); let u31 := R.transF2 (R.symm 9 11 u29) u17; let u32 := R.transF1 u29 u0; let u33 := R.transF2 (R.symm 0 17 u30) (R.symmF u25); let u34 := of_f (fun u_h => c4185 u_h u22 u31); let u35 := R.symm 13 2 (r4_2 hr4025 (R.symmF u5) (R.symmF u23) (R.symmF u6) (R.symmF u32) (R.symmF u4)); let u36 := R.transF1 (R.symm 7 18 u34) u33; let u37 := R.transF2 (R.symm 2 13 u35) (R.symmF u13); c4176 u36 u37 u28
  exact let u0 := hm3997; let u1 := hm4054; let u2 := hm4069; let u3 := hm4073; let u4 := hm4077; let u5 := hm4098; let u6 := hm4120; let u7 := hm4140; let u8 := of_t (fun u_h => c4219 u_h); let u9 := of_f (fun u_h => c4222 u_h); let u10 := R.transF2 (R.symm 12 19 u9) (R.symmF u8); let u11 := R.transF1 (R.symm 12 19 u9) (R.symmF u3); let u12 := R.transF1 (R.symm 12 19 u9) u4; let u13 := R.transF1 (R.symm 12 19 u9) u2; let u14 := R.transF1 (R.symm 12 19 u9) u6; let u15 := of_f (fun u_h => c4192 u_h u12 u13); let u16 := of_f (fun u_h => c4180 u_h u14 u11); let u17 := R.transF2 (R.symm 2 14 u15) u0; let u18 := R.transF2 u16 u1; let u19 := of_f (fun u_h => c4177 u_h u17 u10); R.transC (R.symm 2 14 u15) u19 u18

theorem bad24_106 : ¬ PathGood 2 4 (codeToTourney 7 1069580) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1069580 c
  have hm3997 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm4034 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4110 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4019 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4075 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4124 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4105 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4028 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4044 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4073 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm4098 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4113 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4121 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4016 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4145 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4148 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4010 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4160 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4177 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4004 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4072 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4043 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4128 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4000 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4066 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm3994 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4080 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4092 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4102 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4112 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4163 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4069 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4091 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm4123 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4129 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4012 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hr4022 : R.eq 19 6 = false → R.eq 19 3 = false → R.eq 19 4 = false → R.eq 6 3 = false → R.eq 6 4 = false → R.eq 3 4 = false → False := hr4_of hnorain 6 4 0 3 1 rfl
  have hr4049 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 4 1 2 0 rfl
  have hr4055 : R.eq 20 19 = false → R.eq 20 6 = false → R.eq 20 3 = false → R.eq 19 6 = false → R.eq 19 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 5 6 4 0 3 rfl
  have hr4077 : R.eq 3 9 = false → R.eq 3 8 = false → R.eq 3 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 0 3 4 2 5 rfl
  have hr4115 : R.eq 14 11 = false → R.eq 14 0 = false → R.eq 14 3 = false → R.eq 11 0 = false → R.eq 11 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 4 5 1 0 3 rfl
  have hr4118 : R.eq 20 18 = false → R.eq 20 9 = false → R.eq 20 6 = false → R.eq 18 9 = false → R.eq 18 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 5 6 3 4 0 rfl
  have hr4119 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 4 5 3 2 0 rfl
  have hr4132 : R.eq 20 19 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 6 4 1 0 rfl
  have hr4158 : R.eq 20 18 = false → R.eq 20 5 = false → R.eq 20 1 = false → R.eq 18 5 = false → R.eq 18 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 6 3 2 0 rfl
  have hr4165 : R.eq 20 18 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 6 3 1 0 rfl
  have hr4168 : R.eq 3 9 = false → R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 14 = false → R.eq 9 20 = false → R.eq 14 20 = false → False := hr4_of hnorain 0 3 4 5 6 rfl
  have hr4065 : R.eq 14 13 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 5 3 1 0 rfl
  have hr4006 : R.eq 9 14 = false → R.eq 9 11 = false → R.eq 9 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 3 4 5 1 0 rfl
  have hr4035 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 5 3 4 1 2 rfl
  have c4184 : R.eq 3 19 = false → R.eq 4 6 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4034; let u2 := hm4110; hr4022 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4194 : R.eq 1 7 = false → R.eq 1 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4075; let u2 := hm4124; hr4049 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4198 : R.eq 3 19 = false → R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4105; let u2 := hm4110; hr4055 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4210 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4044; let u2 := hm4073; hr4077 u2 a0 a1 (R.symmF u0) a2 u1
  have c4233 : R.eq 0 14 = false → R.eq 3 11 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4098; let u1 := hm4113; let u2 := hm4121; hr4115 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4236 : R.eq 6 18 = false → R.eq 6 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4145; let u2 := hm4148; hr4118 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4237 : R.eq 1 13 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4160; let u2 := hm4177; hr4119 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4245 : R.eq 0 19 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4019; let u2 := hm4105; hr4132 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4268 : R.eq 1 18 = false → R.eq 1 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4072; let u2 := hm4160; hr4158 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4272 : R.eq 0 18 = false → R.eq 0 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4043; let u2 := hm4128; hr4165 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4275 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4066; let u2 := hm4073; hr4168 u2 a0 a1 u1 a2 u0
  have c4285 : R.eq 9 20 = false → R.eq 18 19 = true → False := fun a0 a1 => let u0 := hm3994; let u1 := hm3997; let u2 := hm4004; let u3 := hm4034; let u4 := hm4066; let u5 := hm4075; let u6 := hm4080; let u7 := hm4092; let u8 := hm4098; let u9 := hm4102; let u10 := hm4110; let u11 := hm4112; let u12 := hm4113; let u13 := hm4121; let u14 := hm4124; let u15 := hm4128; let u16 := hm4145; let u17 := hm4148; let u18 := hm4160; let u19 := hm4163; let u20 := hm4177; let u21 := R.transF1 a1 u10; let u22 := of_f (fun u_h => c4236 u21 u_h a0); let u23 := R.transF1 (R.symm 6 20 u22) u3; let u24 := of_f (fun u_h => c4275 u_h u23 a0); let u25 := R.transF1 (R.symm 3 14 u24) u8; let u26 := R.transF1 (R.symm 3 14 u24) u19; let u27 := R.transF1 (R.symm 3 14 u24) (R.symmF u1); let u28 := R.transF1 (R.symm 3 14 u24) (R.symmF u9); let u29 := R.symm 13 0 (r4_4 hr4065 (R.symmF u20) (R.symmF u27) (R.symmF u25) (R.symmF u11) (R.symmF u15)); let u30 := of_f (fun u_h => c4237 u_h u26 u28); let u31 := R.transF2 (R.symm 0 13 u29) (R.symmF u6); let u32 := R.transF1 (R.symm 0 13 u29) (R.symmF u2); let u33 := R.transF1 (R.symm 1 13 u30) (R.symmF u14); let u34 := r4_1 hr4006 u4 (R.symmF u31) (R.symmF u13) (R.symmF u25) (R.symmF u12); let u35 := R.symm 9 2 (r4_4 hr4035 (R.symmF u6) (R.symmF u32) (R.symmF u33) (R.symmF u7) (R.symmF u5)); R.transC u35 u34 u0
  have c4286 : R.eq 18 19 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4069; let u2 := hm4073; let u3 := hm4091; let u4 := hm4092; let u5 := hm4098; let u6 := hm4105; let u7 := hm4110; let u8 := hm4121; let u9 := hm4123; let u10 := hm4129; let u11 := hm4148; let u12 := of_f (fun u_h => c4285 u_h a0); let u13 := R.transF1 (R.symm 9 20 u12) u2; let u14 := R.transF1 (R.symm 9 20 u12) u11; let u15 := R.transF1 (R.symm 9 20 u12) u4; let u16 := R.transF2 (R.symm 9 20 u12) (R.symmF u1); let u17 := of_f (fun u_h => c4198 u_h u13 u14); let u18 := R.transF1 (R.symm 3 19 u17) u5; let u19 := R.transF2 (R.symm 3 19 u17) (R.symmF u9); let u20 := R.transF2 (R.symm 3 19 u17) (R.symmF u10); let u21 := of_f (fun u_h => c4245 u18 u_h u15); let u22 := of_f (fun u_h => c4210 u20 u_h u16); let u23 := R.transF2 (R.symm 0 20 u21) (R.symmF u0); let u24 := R.transF2 (R.symm 3 12 u22) (R.symmF u3); c4233 u23 u24 u19
  have c4287 : R.eq 9 20 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4069; let u2 := hm4073; let u3 := hm4091; let u4 := hm4092; let u5 := hm4098; let u6 := hm4105; let u7 := hm4110; let u8 := hm4121; let u9 := hm4123; let u10 := hm4129; let u11 := hm4148; let u12 := R.transF1 (R.symm 9 20 a0) u2; let u13 := R.transF1 (R.symm 9 20 a0) u11; let u14 := R.transF1 (R.symm 9 20 a0) u4; let u15 := R.transF2 (R.symm 9 20 a0) (R.symmF u1); let u16 := of_f (fun u_h => c4198 u_h u12 u13); let u17 := R.transF1 (R.symm 3 19 u16) u5; let u18 := R.transF2 (R.symm 3 19 u16) (R.symmF u9); let u19 := R.transF2 (R.symm 3 19 u16) (R.symmF u10); let u20 := of_f (fun u_h => c4245 u17 u_h u14); let u21 := of_f (fun u_h => c4210 u19 u_h u15); let u22 := R.transF2 (R.symm 0 20 u20) (R.symmF u0); let u23 := R.transF2 (R.symm 3 12 u21) (R.symmF u3); c4233 u22 u23 u18
  have c4288 : R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 _ => let u0 := hm3994; let u1 := hm3997; let u2 := hm4004; let u3 := hm4066; let u4 := hm4075; let u5 := hm4080; let u6 := hm4092; let u7 := hm4098; let u8 := hm4102; let u9 := hm4112; let u10 := hm4113; let u11 := hm4121; let u12 := hm4124; let u13 := hm4128; let u14 := hm4160; let u15 := hm4163; let u16 := hm4177; let u17 := of_t (fun u_h => c4287 u_h); let u18 := of_f (fun u_h => c4275 u_h a0 u17); let u19 := R.transF1 (R.symm 3 14 u18) u7; let u20 := R.transF1 (R.symm 3 14 u18) u15; let u21 := R.transF1 (R.symm 3 14 u18) (R.symmF u1); let u22 := R.transF1 (R.symm 3 14 u18) (R.symmF u8); let u23 := R.symm 13 0 (r4_4 hr4065 (R.symmF u16) (R.symmF u21) (R.symmF u19) (R.symmF u9) (R.symmF u13)); let u24 := of_f (fun u_h => c4237 u_h u20 u22); let u25 := R.transF2 (R.symm 0 13 u23) (R.symmF u5); let u26 := R.transF1 (R.symm 0 13 u23) (R.symmF u2); let u27 := R.transF1 (R.symm 1 13 u24) (R.symmF u12); let u28 := r4_1 hr4006 u3 (R.symmF u25) (R.symmF u11) (R.symmF u19) (R.symmF u10); let u29 := R.symm 9 2 (r4_4 hr4035 (R.symmF u5) (R.symmF u26) (R.symmF u27) (R.symmF u6) (R.symmF u4)); R.transC u29 u28 u0
  have c4289 : R.eq 6 20 = false → False := fun a0 => let u0 := hm3997; let u1 := hm4004; let u2 := hm4012; let u3 := hm4034; let u4 := hm4043; let u5 := hm4075; let u6 := hm4098; let u7 := hm4102; let u8 := hm4105; let u9 := hm4110; let u10 := hm4124; let u11 := hm4145; let u12 := hm4148; let u13 := hm4160; let u14 := hm4163; let u15 := of_t (fun u_h => c4286 u_h); let u16 := of_t (fun u_h => c4287 u_h); let u17 := of_f (fun u_h => c4288 u_h a0); let u18 := of_f (fun u_h => c4236 u_h a0 u16); let u19 := R.transF1 (R.symm 3 20 u17) u6; let u20 := R.transF1 (R.symm 3 20 u17) u14; let u21 := R.transF2 (R.symm 3 20 u17) (R.symmF u8); let u22 := R.transF1 (R.symm 3 20 u17) (R.symmF u0); let u23 := R.transF1 (R.symm 3 20 u17) (R.symmF u7); let u24 := R.transF1 u18 u4; let u25 := of_f (fun u_h => c4272 u_h u19 u22); let u26 := of_f (fun u_h => c4268 u_h u20 u23); let u27 := of_f (fun u_h => c4184 u21 u24 u_h); let u28 := R.transF1 (R.symm 0 18 u25) (R.symmF u1); let u29 := R.transF2 (R.symm 1 18 u26) u15; let u30 := R.transF2 (R.symm 1 18 u26) (R.symmF u28); let u31 := R.transF1 (R.symm 4 19 u27) u2; c4194 u30 u29 u31
  exact let u0 := hm3994; let u1 := hm3997; let u2 := hm4004; let u3 := hm4034; let u4 := hm4066; let u5 := hm4075; let u6 := hm4080; let u7 := hm4092; let u8 := hm4098; let u9 := hm4102; let u10 := hm4112; let u11 := hm4113; let u12 := hm4121; let u13 := hm4124; let u14 := hm4128; let u15 := hm4160; let u16 := hm4163; let u17 := hm4177; let u18 := of_t (fun u_h => c4287 u_h); let u19 := of_f (fun u_h => c4289 u_h); let u20 := R.transF1 (R.symm 6 20 u19) u3; let u21 := of_f (fun u_h => c4275 u_h u20 u18); let u22 := R.transF1 (R.symm 3 14 u21) u8; let u23 := R.transF1 (R.symm 3 14 u21) u16; let u24 := R.transF1 (R.symm 3 14 u21) (R.symmF u1); let u25 := R.transF1 (R.symm 3 14 u21) (R.symmF u9); let u26 := R.symm 13 0 (r4_4 hr4065 (R.symmF u17) (R.symmF u24) (R.symmF u22) (R.symmF u10) (R.symmF u14)); let u27 := of_f (fun u_h => c4237 u_h u23 u25); let u28 := R.transF2 (R.symm 0 13 u26) (R.symmF u6); let u29 := R.transF1 (R.symm 0 13 u26) (R.symmF u2); let u30 := R.transF1 (R.symm 1 13 u27) (R.symmF u13); let u31 := r4_1 hr4006 u4 (R.symmF u28) (R.symmF u12) (R.symmF u22) (R.symmF u11); let u32 := R.symm 9 2 (r4_4 hr4035 (R.symmF u6) (R.symmF u29) (R.symmF u30) (R.symmF u7) (R.symmF u5)); R.transC u32 u31 u0

theorem bad24_107 : ¬ PathGood 2 4 (codeToTourney 7 1102340) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1102340 c
  have hm4022 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4079 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4141 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4071 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4198 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm4204 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4045 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4049 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4104 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm4067 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4166 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4020 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4009 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4138 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4200 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4183 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4013 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4033 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4148 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4177 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4201 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4004 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4085 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4102 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4059 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4031 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4038 : R.eq 15 16 = false := hm2_of hnomono 0 6 1 rfl
  have hm4047 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4092 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4108 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4118 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4123 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4144 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4172 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4175 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm3999 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4019 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4012 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4023 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4077 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4125 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4143 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hr4052 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 4 1 2 0 rfl
  have hr4076 : R.eq 12 20 = false → R.eq 12 16 = false → R.eq 12 0 = false → R.eq 20 16 = false → R.eq 20 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 2 5 6 1 0 rfl
  have hr4091 : R.eq 10 15 = false → R.eq 10 18 = false → R.eq 10 4 = false → R.eq 15 18 = false → R.eq 15 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 0 6 3 1 rfl
  have hr4103 : R.eq 15 18 = false → R.eq 15 9 = false → R.eq 15 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 0 6 3 4 5 rfl
  have hr4109 : R.eq 9 14 = false → R.eq 9 10 = false → R.eq 9 15 = false → R.eq 14 10 = false → R.eq 14 15 = false → R.eq 10 15 = false → False := hr4_of hnorain 3 4 5 0 6 rfl
  have hr4124 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 6 4 5 3 2 rfl
  have hr4134 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 4 5 3 2 0 rfl
  have hr4147 : R.eq 13 3 = false → R.eq 13 15 = false → R.eq 13 19 = false → R.eq 3 15 = false → R.eq 3 19 = false → R.eq 15 19 = false → False := hr4_of hnorain 5 3 0 6 4 rfl
  have hr4162 : R.eq 5 12 = false → R.eq 5 10 = false → R.eq 5 15 = false → R.eq 12 10 = false → R.eq 12 15 = false → R.eq 10 15 = false → False := hr4_of hnorain 3 2 5 0 6 rfl
  have hr4174 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 3 4 1 0 rfl
  have hr4203 : R.eq 15 19 = false → R.eq 15 14 = false → R.eq 15 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 0 6 4 5 3 rfl
  have hr4051 : R.eq 13 9 = false → R.eq 13 6 = false → R.eq 13 15 = false → R.eq 9 6 = false → R.eq 9 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 5 3 4 0 6 rfl
  have hr4014 : R.eq 15 19 = false → R.eq 15 8 = false → R.eq 15 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 0 6 4 2 5 rfl
  have hr3992 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 20 18 = false → R.eq 20 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 4 5 6 3 0 rfl
  have hr4034 : R.eq 15 18 = false → R.eq 15 5 = false → R.eq 15 12 = false → R.eq 18 5 = false → R.eq 18 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 0 6 3 2 5 rfl
  have hr4025 : R.eq 19 8 = false → R.eq 19 12 = false → R.eq 19 10 = false → R.eq 8 12 = false → R.eq 8 10 = false → R.eq 12 10 = false → False := hr4_of hnorain 6 4 2 5 0 rfl
  have hr4083 : R.eq 12 13 = false → R.eq 12 4 = false → R.eq 12 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 5 3 1 0 rfl
  have c4218 : R.eq 1 7 = false → R.eq 1 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4079; let u2 := hm4141; hr4052 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4233 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 12 16 = false → False := fun a0 a1 a2 => let u0 := hm4071; let u1 := hm4198; let u2 := hm4204; hr4076 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4243 : R.eq 4 10 = false → R.eq 10 18 = false → R.eq 4 15 = false → False := fun a0 a1 a2 => let u0 := hm4045; let u1 := hm4049; let u2 := hm4104; hr4091 u2 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u0)
  have c4251 : R.eq 9 15 = false → R.eq 14 15 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4049; let u1 := hm4067; let u2 := hm4166; hr4103 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4255 : R.eq 9 10 = false → R.eq 9 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4067; let u2 := hm4104; hr4109 u1 a0 a1 (R.symmF u0) a2 u2
  have c4267 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4138; let u2 := hm4200; hr4124 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4274 : R.eq 1 13 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4183; let u2 := hm4200; hr4134 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4282 : R.eq 3 19 = false → R.eq 13 15 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4033; let u2 := hm4148; hr4147 (R.symmF u2) a1 a2 u0 a0 u1
  have c4296 : R.eq 5 10 = false → R.eq 5 15 = false → R.eq 12 15 = false → False := fun a0 a1 a2 => let u0 := hm4104; let u1 := hm4177; let u2 := hm4201; hr4162 u1 a0 a1 (R.symmF u2) a2 u0
  have c4306 : R.eq 0 9 = false → R.eq 0 13 = false → R.eq 7 13 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4085; let u2 := hm4102; hr4174 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4328 : R.eq 13 15 = false → R.eq 14 15 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4138; let u2 := hm4200; hr4203 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4330 : R.eq 13 19 = false → R.eq 18 19 = true → False := fun a0 a1 => let u0 := hm4059; let u1 := hm4085; let u2 := hm4138; let u3 := hm4148; let u4 := hm4166; let u5 := hm4200; let u6 := R.transF1 (R.symm 18 19 a1) u0; let u7 := of_f (fun u_h => c4282 u6 u_h a0); let u8 := R.transF1 (R.symm 13 15 u7) (R.symmF u5); let u9 := R.transF1 (R.symm 13 15 u7) u1; let u10 := of_f (fun u_h => c4251 u9 u8 u_h); R.transC u10 a1 u2
  have c4331 : R.eq 18 19 = true → False := fun a0 => let u0 := hm4022; let u1 := hm4031; let u2 := hm4033; let u3 := hm4038; let u4 := hm4047; let u5 := hm4085; let u6 := hm4092; let u7 := hm4108; let u8 := hm4118; let u9 := hm4123; let u10 := hm4144; let u11 := hm4172; let u12 := hm4175; let u13 := hm4198; let u14 := hm4204; let u15 := of_f (fun u_h => c4330 u_h a0); let u16 := R.transF2 (R.symm 13 19 u15) u8; let u17 := R.transF1 u15 u9; let u18 := R.transF2 (R.symm 13 19 u15) (R.symmF u2); let u19 := R.transF1 u15 u0; let u20 := R.transF1 (R.symm 13 19 u15) u7; let u21 := r4_4 hr4051 (R.symmF u5) (R.symmF u17) u18 (R.symmF u11) u6; let u22 := R.transF1 u21 u12; let u23 := R.transF1 (R.symm 9 15 u21) u1; let u24 := of_f (fun u_h => c4306 u22 u_h u19); let u25 := R.symm 15 12 (r4_2 hr4014 u2 (R.symmF u23) (R.symmF u10) (R.symmF u20) u4); let u26 := R.transF2 (R.symm 0 13 u24) u16; let u27 := R.transF2 (R.symm 0 13 u24) (R.symmF u7); let u28 := R.transF2 (R.symm 12 15 u25) u3; c4233 u27 u26 u28
  have c4332 : R.eq 13 19 = true → False := fun a0 => let u0 := hm4022; let u1 := hm4031; let u2 := hm4033; let u3 := hm4038; let u4 := hm4047; let u5 := hm4085; let u6 := hm4092; let u7 := hm4108; let u8 := hm4118; let u9 := hm4123; let u10 := hm4144; let u11 := hm4172; let u12 := hm4175; let u13 := hm4198; let u14 := hm4204; let u15 := R.transF2 (R.symm 13 19 a0) u8; let u16 := R.transF1 a0 u9; let u17 := R.transF2 (R.symm 13 19 a0) (R.symmF u2); let u18 := R.transF1 a0 u0; let u19 := R.transF1 (R.symm 13 19 a0) u7; let u20 := r4_4 hr4051 (R.symmF u5) (R.symmF u16) u17 (R.symmF u11) u6; let u21 := R.transF1 u20 u12; let u22 := R.transF1 (R.symm 9 15 u20) u1; let u23 := of_f (fun u_h => c4306 u21 u_h u18); let u24 := R.symm 15 12 (r4_2 hr4014 u2 (R.symmF u22) (R.symmF u10) (R.symmF u19) u4); let u25 := R.transF2 (R.symm 0 13 u23) u15; let u26 := R.transF2 (R.symm 0 13 u23) (R.symmF u7); let u27 := R.transF2 (R.symm 12 15 u24) u3; c4233 u26 u25 u27
  have c4333 : R.eq 13 15 = false → False := fun a0 => let u0 := hm3999; let u1 := hm4013; let u2 := hm4019; let u3 := hm4049; let u4 := hm4059; let u5 := hm4118; let u6 := hm4148; let u7 := of_t (fun u_h => c4332 u_h); let u8 := of_f (fun u_h => c4328 a0 u_h u7); let u9 := of_f (fun u_h => c4282 u_h a0 u7); let u10 := R.transF1 u8 u1; let u11 := R.transF2 (R.symm 14 15 u8) u3; let u12 := R.transF2 (R.symm 3 19 u9) u5; hr3992 u0 u11 (R.symmF u10) (R.symmF u2) (R.symmF u12) (R.symmF u4)
  exact let u0 := hm4004; let u1 := hm4009; let u2 := hm4012; let u3 := hm4020; let u4 := hm4023; let u5 := hm4031; let u6 := hm4045; let u7 := hm4047; let u8 := hm4049; let u9 := hm4077; let u10 := hm4079; let u11 := hm4085; let u12 := hm4104; let u13 := hm4108; let u14 := hm4125; let u15 := hm4138; let u16 := hm4141; let u17 := hm4143; let u18 := hm4144; let u19 := hm4166; let u20 := hm4175; let u21 := hm4177; let u22 := hm4183; let u23 := hm4200; let u24 := hm4201; let u25 := of_t (fun u_h => c4331 u_h); let u26 := of_t (fun u_h => c4332 u_h); let u27 := of_f (fun u_h => c4333 u_h); let u28 := R.transF1 u27 u20; let u29 := R.transF1 u27 u4; let u30 := R.transF1 (R.symm 13 15 u27) u14; let u31 := R.transF1 (R.symm 13 15 u27) (R.symmF u23); let u32 := R.transF1 (R.symm 13 15 u27) u1; let u33 := R.transF1 (R.symm 13 15 u27) u11; let u34 := R.transF1 (R.symm 13 15 u27) u13; let u35 := of_f (fun u_h => c4296 u_h u32 u34); let u36 := of_f (fun u_h => c4255 u_h u33 u31); let u37 := of_f (fun u_h => c4251 u33 u31 u_h); let u38 := R.symm 18 12 (r4_4 hr4034 u8 (R.symmF u32) (R.symmF u34) (R.symmF u9) u21); let u39 := R.transF2 (R.symm 5 10 u35) u3; let u40 := R.transF2 u35 u9; let u41 := R.transF1 (R.symm 9 10 u36) u5; let u42 := R.transF2 (R.symm 12 18 u38) u25; let u43 := R.trans 12 18 14 u38 (R.symm 14 18 u37); let u44 := R.transF1 u38 u6; let u45 := of_f (fun u_h => c4267 u39 u_h u26); let u46 := of_f (fun u_h => c4274 u29 u_h u39); let u47 := of_f (fun u_h => c4243 u_h u40 u30); let u48 := R.symm 19 10 (r4_2 hr4025 (R.symmF u18) (R.symmF u42) u7 u41 (R.symmF u24)); let u49 := R.symm 12 0 (r4_2 hr4083 u13 (R.symmF u44) (R.symmF u14) (R.symmF u28) (R.symmF u17)); let u50 := R.transF1 (R.symm 5 19 u45) u22; let u51 := R.trans 1 14 12 u46 (R.symm 12 14 u43); let u52 := R.transF1 (R.symm 4 10 u47) u2; let u53 := R.transF1 (R.symm 10 19 u48) u52; let u54 := R.transF1 (R.symm 0 12 u49) (R.symmF u0); let u55 := of_f (fun u_h => c4218 u_h u50 u53); R.transC (R.symm 1 7 u55) u51 u54

theorem bad24_108 : ¬ PathGood 2 4 (codeToTourney 7 1069585) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1069585 c
  have hm4006 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4049 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4092 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4020 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm4022 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4045 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4000 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4107 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4156 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4009 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4034 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4073 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4096 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4027 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4071 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm3994 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4005 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4140 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm4060 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4138 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4085 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4127 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4133 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4088 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4106 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4118 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4091 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4117 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm3992 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4002 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4037 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4116 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4062 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4103 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4113 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4129 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4143 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4149 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm4035 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4065 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hr4017 : R.eq 20 18 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 6 3 0 1 rfl
  have hr4030 : R.eq 16 4 = false → R.eq 16 9 = false → R.eq 16 8 = false → R.eq 4 9 = false → R.eq 4 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 6 1 3 4 2 rfl
  have hr4036 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 5 3 2 1 rfl
  have hr4041 : R.eq 19 7 = false → R.eq 19 4 = false → R.eq 19 5 = false → R.eq 7 4 = false → R.eq 7 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 6 4 1 3 2 rfl
  have hr4047 : R.eq 20 19 = false → R.eq 20 7 = false → R.eq 20 4 = false → R.eq 19 7 = false → R.eq 19 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 5 6 4 1 3 rfl
  have hr4054 : R.eq 13 9 = false → R.eq 13 8 = false → R.eq 13 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 5 3 4 2 0 rfl
  have hr4056 : R.eq 14 20 = false → R.eq 14 17 = false → R.eq 14 1 = false → R.eq 20 17 = false → R.eq 20 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 4 5 6 2 0 rfl
  have hr4068 : R.eq 4 9 = false → R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 14 = false → R.eq 9 20 = false → R.eq 14 20 = false → False := hr4_of hnorain 1 3 4 5 6 rfl
  have hr4110 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 4 5 3 2 0 rfl
  have hr4112 : R.eq 20 18 = false → R.eq 20 9 = false → R.eq 20 7 = false → R.eq 18 9 = false → R.eq 18 7 = false → R.eq 9 7 = false → False := hr4_of hnorain 5 6 3 4 1 rfl
  have hr4115 : R.eq 7 4 = false → R.eq 7 5 = false → R.eq 7 12 = false → R.eq 4 5 = false → R.eq 4 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 4 1 3 2 5 rfl
  have hr4123 : R.eq 17 12 = false → R.eq 17 13 = false → R.eq 17 9 = false → R.eq 12 13 = false → R.eq 12 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 6 2 5 3 4 rfl
  have hr4124 : R.eq 14 13 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 4 5 3 0 1 rfl
  have hr4128 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr4015 : R.eq 20 19 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 5 6 4 0 1 rfl
  have hr4012 : R.eq 16 4 = false → R.eq 16 9 = false → R.eq 16 14 = false → R.eq 4 9 = false → R.eq 4 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 6 1 3 4 5 rfl
  have c4163 : R.eq 0 18 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4049; let u2 := hm4092; hr4017 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4165 : R.eq 4 8 = false → R.eq 8 16 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4022; let u2 := hm4045; hr4030 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u1)
  have c4167 : R.eq 2 13 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4107; let u2 := hm4156; hr4036 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4169 : R.eq 4 19 = false → R.eq 5 7 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4034; let u2 := hm4073; hr4041 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4172 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4034; let u2 := hm4096; hr4047 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4177 : R.eq 1 9 = false → R.eq 1 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4027; let u2 := hm4071; hr4054 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4179 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4005; let u2 := hm4140; hr4056 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4185 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4045; let u2 := hm4060; hr4068 u1 a0 a1 u2 a2 u0
  have c4210 : R.eq 1 13 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4138; let u2 := hm4156; hr4110 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4211 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4085; let u2 := hm4127; hr4112 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4213 : R.eq 4 12 = false → R.eq 5 7 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4073; let u2 := hm4133; hr4115 (R.symmF u0) (R.symmF a1) a2 u1 a0 u2
  have c4218 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4071; let u1 := hm4088; let u2 := hm4106; hr4123 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c4219 : R.eq 0 13 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4092; let u1 := hm4118; let u2 := hm4156; hr4124 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4222 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4091; let u2 := hm4117; hr4128 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4245 : R.eq 9 20 = false → R.eq 18 19 = true → False := fun a0 a1 => let u0 := hm3992; let u1 := hm4002; let u2 := hm4009; let u3 := hm4034; let u4 := hm4037; let u5 := hm4060; let u6 := hm4071; let u7 := hm4073; let u8 := hm4091; let u9 := hm4107; let u10 := hm4116; let u11 := hm4127; let u12 := hm4138; let u13 := hm4156; let u14 := R.transF1 a1 u2; let u15 := of_f (fun u_h => c4211 u14 u_h a0); let u16 := R.transF1 (R.symm 7 20 u15) u3; let u17 := of_f (fun u_h => c4185 u_h u16 a0); let u18 := R.transF1 (R.symm 4 14 u17) u10; let u19 := R.transF1 (R.symm 4 14 u17) u0; let u20 := R.transF1 (R.symm 4 14 u17) u1; let u21 := R.transF1 (R.symm 4 14 u17) (R.symmF u7); let u22 := of_f (fun u_h => c4219 u_h u18 u19); let u23 := of_f (fun u_h => c4167 u_h u20 u21); let u24 := R.transF1 (R.symm 0 13 u22) (R.symmF u8); let u25 := R.transF1 (R.symm 2 13 u23) (R.symmF u4); let u26 := of_f (fun u_h => c4210 u24 u_h u21); let u27 := of_f (fun u_h => c4177 u_h u24 u25); R.transC (R.symm 1 9 u27) u26 u5
  have c4246 : R.eq 18 19 = true → False := fun a0 => let u0 := hm4005; let u1 := hm4020; let u2 := hm4045; let u3 := hm4060; let u4 := hm4062; let u5 := hm4071; let u6 := hm4085; let u7 := hm4091; let u8 := hm4096; let u9 := hm4103; let u10 := hm4113; let u11 := hm4116; let u12 := hm4117; let u13 := hm4129; let u14 := hm4140; let u15 := hm4143; let u16 := hm4149; let u17 := hm4156; let u18 := of_f (fun u_h => c4245 u_h a0); let u19 := R.transF1 (R.symm 9 20 u18) u13; let u20 := R.transF2 (R.symm 9 20 u18) (R.symmF u14); let u21 := R.transF1 (R.symm 9 20 u18) u2; let u22 := R.transF1 (R.symm 9 20 u18) u6; let u23 := R.transF2 (R.symm 9 20 u18) (R.symmF u4); let u24 := R.transF2 (R.symm 9 20 u18) (R.symmF u16); let u25 := of_f (fun u_h => c4172 u_h u21 u22); let u26 := of_f (fun u_h => c4218 u23 u20 u_h); let u27 := R.transF1 (R.symm 4 19 u25) u11; let u28 := R.transF2 (R.symm 4 19 u25) (R.symmF u10); let u29 := R.transF2 (R.symm 4 19 u25) (R.symmF u12); let u30 := R.transF1 u26 u0; let u31 := R.transF1 (R.symm 13 17 u26) (R.symmF u17); let u32 := R.symm 20 0 (r4_2 hr4015 (R.symmF u8) (R.symmF u19) (R.symmF u9) (R.symmF u27) (R.symmF u15)); let u33 := R.symm 16 14 (r4_2 hr4012 (R.symmF u1) (R.symmF u24) u2 u28 u3); let u34 := of_f (fun u_h => c4165 u29 u_h u24); let u35 := R.transF1 (R.symm 0 20 u32) (R.symmF u7); let u36 := R.transF1 (R.symm 14 16 u33) u17; let u37 := R.transF2 (R.symm 8 16 u34) (R.symmF u36); let u38 := of_f (fun u_h => c4179 u_h u35 u31); let u39 := of_f (fun u_h => c4177 u_h u30 u37); R.transC (R.symm 1 9 u39) u38 u3
  have c4247 : R.eq 9 20 = true → False := fun a0 => let u0 := hm4005; let u1 := hm4020; let u2 := hm4045; let u3 := hm4060; let u4 := hm4062; let u5 := hm4071; let u6 := hm4085; let u7 := hm4091; let u8 := hm4096; let u9 := hm4103; let u10 := hm4113; let u11 := hm4116; let u12 := hm4117; let u13 := hm4129; let u14 := hm4140; let u15 := hm4143; let u16 := hm4149; let u17 := hm4156; let u18 := R.transF1 (R.symm 9 20 a0) u13; let u19 := R.transF2 (R.symm 9 20 a0) (R.symmF u14); let u20 := R.transF1 (R.symm 9 20 a0) u2; let u21 := R.transF1 (R.symm 9 20 a0) u6; let u22 := R.transF2 (R.symm 9 20 a0) (R.symmF u4); let u23 := R.transF2 (R.symm 9 20 a0) (R.symmF u16); let u24 := of_f (fun u_h => c4172 u_h u20 u21); let u25 := of_f (fun u_h => c4218 u22 u19 u_h); let u26 := R.transF1 (R.symm 4 19 u24) u11; let u27 := R.transF2 (R.symm 4 19 u24) (R.symmF u10); let u28 := R.transF2 (R.symm 4 19 u24) (R.symmF u12); let u29 := R.transF1 u25 u0; let u30 := R.transF1 (R.symm 13 17 u25) (R.symmF u17); let u31 := R.symm 20 0 (r4_2 hr4015 (R.symmF u8) (R.symmF u18) (R.symmF u9) (R.symmF u26) (R.symmF u15)); let u32 := R.symm 16 14 (r4_2 hr4012 (R.symmF u1) (R.symmF u23) u2 u27 u3); let u33 := of_f (fun u_h => c4165 u28 u_h u23); let u34 := R.transF1 (R.symm 0 20 u31) (R.symmF u7); let u35 := R.transF1 (R.symm 14 16 u32) u17; let u36 := R.transF2 (R.symm 8 16 u33) (R.symmF u35); let u37 := of_f (fun u_h => c4177 u_h u29 u36); let u38 := R.transF2 (R.symm 1 9 u37) u3; c4179 u38 u34 u30
  have c4248 : R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 _ => let u0 := hm3992; let u1 := hm4002; let u2 := hm4037; let u3 := hm4060; let u4 := hm4071; let u5 := hm4073; let u6 := hm4091; let u7 := hm4107; let u8 := hm4116; let u9 := hm4138; let u10 := hm4156; let u11 := of_t (fun u_h => c4247 u_h); let u12 := of_f (fun u_h => c4185 u_h a0 u11); let u13 := R.transF1 (R.symm 4 14 u12) u8; let u14 := R.transF1 (R.symm 4 14 u12) u0; let u15 := R.transF1 (R.symm 4 14 u12) u1; let u16 := R.transF1 (R.symm 4 14 u12) (R.symmF u5); let u17 := of_f (fun u_h => c4219 u_h u13 u14); let u18 := of_f (fun u_h => c4167 u_h u15 u16); let u19 := R.transF1 (R.symm 0 13 u17) (R.symmF u6); let u20 := R.transF1 (R.symm 2 13 u18) (R.symmF u2); let u21 := of_f (fun u_h => c4210 u19 u_h u16); let u22 := of_f (fun u_h => c4177 u_h u19 u20); R.transC (R.symm 1 9 u22) u21 u3
  have c4249 : R.eq 7 20 = false → False := fun a0 => let u0 := hm3992; let u1 := hm4035; let u2 := hm4049; let u3 := hm4062; let u4 := hm4065; let u5 := hm4073; let u6 := hm4092; let u7 := hm4096; let u8 := hm4116; let u9 := hm4127; let u10 := hm4133; let u11 := hm4138; let u12 := of_t (fun u_h => c4246 u_h); let u13 := of_t (fun u_h => c4247 u_h); let u14 := of_f (fun u_h => c4248 u_h a0); let u15 := of_f (fun u_h => c4211 u_h a0 u13); let u16 := R.transF1 (R.symm 4 20 u14) u8; let u17 := R.transF2 (R.symm 4 20 u14) (R.symmF u7); let u18 := R.transF1 (R.symm 4 20 u14) u0; let u19 := R.transF2 (R.symm 4 20 u14) (R.symmF u3); let u20 := R.transF1 u15 u4; let u21 := of_f (fun u_h => c4163 u_h u16 u18); let u22 := of_f (fun u_h => c4213 u19 u20 u_h); let u23 := of_f (fun u_h => c4169 u17 u20 u_h); let u24 := R.trans 0 18 7 u21 (R.symm 7 18 u15); let u25 := R.transF2 (R.symm 0 18 u21) u12; let u26 := R.transF2 (R.symm 7 12 u22) (R.symmF u1); let u27 := R.transF1 (R.symm 5 19 u23) u11; let u28 := R.transF2 (R.symm 0 7 u24) u26; c4222 u28 u25 u27
  exact let u0 := hm3992; let u1 := hm4002; let u2 := hm4034; let u3 := hm4037; let u4 := hm4060; let u5 := hm4071; let u6 := hm4073; let u7 := hm4091; let u8 := hm4107; let u9 := hm4116; let u10 := hm4138; let u11 := hm4156; let u12 := of_t (fun u_h => c4247 u_h); let u13 := of_f (fun u_h => c4249 u_h); let u14 := R.transF1 (R.symm 7 20 u13) u2; let u15 := of_f (fun u_h => c4185 u_h u14 u12); let u16 := R.transF1 (R.symm 4 14 u15) u9; let u17 := R.transF1 (R.symm 4 14 u15) u0; let u18 := R.transF1 (R.symm 4 14 u15) u1; let u19 := R.transF1 (R.symm 4 14 u15) (R.symmF u6); let u20 := of_f (fun u_h => c4219 u_h u16 u17); let u21 := of_f (fun u_h => c4167 u_h u18 u19); let u22 := R.transF1 (R.symm 0 13 u20) (R.symmF u7); let u23 := R.transF1 (R.symm 2 13 u21) (R.symmF u3); let u24 := of_f (fun u_h => c4210 u22 u_h u19); let u25 := of_f (fun u_h => c4177 u_h u22 u23); R.transC (R.symm 1 9 u25) u24 u4

theorem bad24_109 : ¬ PathGood 2 4 (codeToTourney 7 1069586) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1069586 c
  have hm4013 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4060 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4160 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4027 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4043 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4148 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4014 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4068 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4147 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm4070 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4170 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm4178 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4112 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4145 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm4038 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4121 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4130 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4008 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4175 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4029 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4072 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4161 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm4176 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4103 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4135 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4134 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4150 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm3997 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4083 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4045 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4025 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm4055 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4094 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm4105 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4106 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4123 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4124 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4131 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm3994 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4085 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4128 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4155 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hr4030 : R.eq 20 18 = false → R.eq 20 3 = false → R.eq 20 1 = false → R.eq 18 3 = false → R.eq 18 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 5 6 3 0 2 rfl
  have hr4040 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 12 = false → R.eq 9 8 = false → R.eq 9 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 6 3 4 2 5 rfl
  have hr4046 : R.eq 9 14 = false → R.eq 9 10 = false → R.eq 9 1 = false → R.eq 14 10 = false → R.eq 14 1 = false → R.eq 10 1 = false → False := hr4_of hnorain 3 4 5 0 2 rfl
  have hr4073 : R.eq 12 20 = false → R.eq 12 16 = false → R.eq 12 0 = false → R.eq 20 16 = false → R.eq 20 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 2 5 6 1 0 rfl
  have hr4075 : R.eq 1 12 = false → R.eq 1 20 = false → R.eq 1 19 = false → R.eq 12 20 = false → R.eq 12 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 0 2 5 6 4 rfl
  have hr4102 : R.eq 19 6 = false → R.eq 19 1 = false → R.eq 19 12 = false → R.eq 6 1 = false → R.eq 6 12 = false → R.eq 1 12 = false → False := hr4_of hnorain 6 4 0 2 5 rfl
  have hr4111 : R.eq 19 14 = false → R.eq 19 10 = false → R.eq 19 1 = false → R.eq 14 10 = false → R.eq 14 1 = false → R.eq 10 1 = false → False := hr4_of hnorain 6 4 5 0 2 rfl
  have hr4122 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 5 = false → R.eq 14 13 = false → R.eq 14 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 6 4 5 3 2 rfl
  have hr4138 : R.eq 20 17 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 6 2 1 0 rfl
  have hr4151 : R.eq 9 8 = false → R.eq 9 12 = false → R.eq 9 10 = false → R.eq 8 12 = false → R.eq 8 10 = false → R.eq 12 10 = false → False := hr4_of hnorain 3 4 2 5 0 rfl
  have hr4082 : R.eq 19 14 = false → R.eq 19 13 = false → R.eq 19 3 = false → R.eq 14 13 = false → R.eq 14 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 6 4 5 3 0 rfl
  have hr4021 : R.eq 19 8 = false → R.eq 19 12 = false → R.eq 19 10 = false → R.eq 8 12 = false → R.eq 8 10 = false → R.eq 12 10 = false → False := hr4_of hnorain 6 4 2 5 0 rfl
  have hr4093 : R.eq 14 13 = false → R.eq 14 3 = false → R.eq 14 1 = false → R.eq 13 3 = false → R.eq 13 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 4 5 3 0 2 rfl
  have hr4024 : R.eq 20 16 = false → R.eq 20 4 = false → R.eq 20 9 = false → R.eq 16 4 = false → R.eq 16 9 = false → R.eq 4 9 = false → False := hr4_of hnorain 5 6 1 3 4 rfl
  have hr4079 : R.eq 17 12 = false → R.eq 17 11 = false → R.eq 17 4 = false → R.eq 12 11 = false → R.eq 12 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 6 2 5 1 3 rfl
  have hr4081 : R.eq 19 14 = false → R.eq 19 11 = false → R.eq 19 4 = false → R.eq 14 11 = false → R.eq 14 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 6 4 5 1 3 rfl
  have c4184 : R.eq 1 18 = false → R.eq 1 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4060; let u2 := hm4160; hr4030 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4187 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4043; let u2 := hm4148; hr4040 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4190 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4068; let u2 := hm4147; hr4046 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4209 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 12 16 = false → False := fun a0 a1 a2 => let u0 := hm4070; let u1 := hm4170; let u2 := hm4178; hr4073 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4210 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4070; let u1 := hm4112; let u2 := hm4145; hr4075 u2 a1 a0 u0 a2 (R.symmF u1)
  have c4226 : R.eq 1 19 = false → R.eq 6 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4121; let u2 := hm4145; hr4102 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4232 : R.eq 1 14 = false → R.eq 1 19 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4130; let u2 := hm4147; hr4111 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4241 : R.eq 5 14 = false → R.eq 5 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4130; let u2 := hm4175; hr4122 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4249 : R.eq 0 17 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4029; let u1 := hm4072; let u2 := hm4161; hr4138 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4258 : R.eq 8 10 = false → R.eq 9 10 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4043; let u2 := hm4176; hr4151 (R.symmF u0) a2 a1 u1 a0 (R.symmF u2)
  have c4280 : R.eq 12 19 = true → R.eq 3 19 = false → False := fun a0 a1 => let u0 := hm4103; let u1 := hm4130; let u2 := hm4135; let u3 := hm4145; let u4 := hm4147; let u5 := hm4160; let u6 := hm4175; let u7 := hm4176; let u8 := R.transF1 (R.symm 12 19 a0) (R.symmF u0); let u9 := R.transF1 (R.symm 12 19 a0) u3; let u10 := R.transF1 (R.symm 12 19 a0) u7; let u11 := of_f (fun u_h => c4232 u_h u9 u10); let u12 := R.transF1 (R.symm 1 14 u11) (R.symmF u5); hr4082 (R.symmF u1) (R.symmF u8) (R.symmF a1) (R.symmF u6) (R.symmF u12) (R.symmF u2)
  have c4281 : R.eq 18 19 = true → False := fun a0 => let u0 := hm4027; let u1 := hm4043; let u2 := hm4060; let u3 := hm4068; let u4 := hm4121; let u5 := hm4130; let u6 := hm4134; let u7 := hm4145; let u8 := hm4147; let u9 := hm4148; let u10 := hm4150; let u11 := hm4176; let u12 := R.transF1 (R.symm 18 19 a0) u2; let u13 := of_t (fun u_h => c4280 u_h u12); let u14 := R.transF1 a0 u13; let u15 := R.transF1 a0 u6; let u16 := of_f (fun u_h => c4187 u15 u_h u14); let u17 := R.transF1 (R.symm 9 12 u16) u10; let u18 := of_f (fun u_h => c4226 u_h u17 u13); let u19 := R.transF1 (R.symm 1 19 u18) (R.symmF u8); let u20 := R.transF2 (R.symm 1 19 u18) (R.symmF u5); let u21 := r4_4 hr4021 (R.symmF u6) (R.symmF u13) (R.symmF u19) u1 (R.symmF u11); let u22 := R.transF1 (R.symm 8 10 u21) (R.symmF u0); let u23 := of_f (fun u_h => c4190 u_h u20 u22); R.transC u23 u16 u7
  have c4282 : R.eq 3 14 = true → R.eq 10 19 = false → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4060; let u2 := hm4112; let u3 := hm4130; let u4 := hm4147; let u5 := hm4160; let u6 := of_t (fun u_h => c4281 u_h); let u7 := R.transF2 (R.symm 3 14 a0) u0; let u8 := R.transF1 (R.symm 3 14 a0) u5; let u9 := of_f (fun u_h => c4232 u8 u_h a1); let u10 := R.transF2 (R.symm 1 19 u9) u2; let u11 := R.transF2 (R.symm 1 19 u9) (R.symmF u6); c4184 u11 u10 u7
  have c4283 : R.eq 1 19 = true → R.eq 3 14 = false → R.eq 2 10 = false → False := fun a0 a1 _ => let u0 := hm4027; let u1 := hm4043; let u2 := hm4068; let u3 := hm4083; let u4 := hm4130; let u5 := hm4134; let u6 := hm4135; let u7 := hm4147; let u8 := hm4160; let u9 := hm4175; let u10 := hm4176; let u11 := R.transF1 (R.symm 1 19 a0) (R.symmF u7); let u12 := R.transF1 (R.symm 1 19 a0) (R.symmF u8); let u13 := of_t (fun u_h => c4280 u_h u12); let u14 := r4_4 hr4021 (R.symmF u5) (R.symmF u13) (R.symmF u11) u1 (R.symmF u10); let u15 := R.transF2 (R.symm 1 19 a0) (R.symmF u4); let u16 := R.transF1 (R.symm 8 10 u14) (R.symmF u0); let u17 := R.symm 13 1 (r4_4 hr4093 (R.symmF u9) (R.symmF a1) (R.symmF u15) (R.symmF u6) (R.symmF u8)); let u18 := of_f (fun u_h => c4190 u_h u15 u16); R.transC (R.symm 1 9 u18) u17 u3
  have c4284 : R.eq 10 19 = false → R.eq 12 19 = false → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4043; let u2 := hm4045; let u3 := hm4112; let u4 := hm4130; let u5 := hm4134; let u6 := hm4145; let u7 := hm4147; let u8 := hm4176; let u9 := r4_4 hr4021 (R.symmF u5) (R.symmF a1) (R.symmF a0) u1 (R.symmF u8); let u10 := of_t (fun u_h => c4282 u_h a0); let u11 := R.transF1 (R.symm 8 10 u9) u2; let u12 := of_t (fun u_h => c4283 u_h u10 u11); let u13 := of_f (fun u_h => c4210 u12 u_h a1); let u14 := of_f (fun u_h => c4232 u_h u12 a0); R.transC (R.symm 1 14 u14) u13 u0
  have c4285 : R.eq 12 19 = false → False := fun a0 => let u0 := hm4025; let u1 := hm4055; let u2 := hm4094; let u3 := hm4105; let u4 := hm4106; let u5 := hm4112; let u6 := hm4121; let u7 := hm4123; let u8 := hm4124; let u9 := hm4131; let u10 := hm4134; let u11 := hm4145; let u12 := hm4147; let u13 := hm4150; let u14 := hm4161; let u15 := hm4170; let u16 := hm4176; let u17 := hm4178; let u18 := of_f (fun u_h => c4284 u_h a0); let u19 := R.transF2 (R.symm 10 19 u18) u5; let u20 := R.transF1 (R.symm 10 19 u18) u12; let u21 := R.transF1 u18 u10; let u22 := of_f (fun u_h => c4210 u20 u_h a0); let u23 := of_f (fun u_h => c4226 u20 u_h a0); let u24 := R.transF1 (R.symm 1 20 u22) u4; let u25 := R.transF1 (R.symm 1 20 u22) (R.symmF u9); let u26 := R.transF1 (R.symm 6 12 u23) (R.symmF u13); let u27 := of_f (fun u_h => c4249 u_h u24 u25); let u28 := of_f (fun u_h => c4258 u21 u_h u26); let u29 := R.transF2 (R.symm 0 17 u27) (R.symmF u8); let u30 := R.transF1 (R.symm 0 17 u27) (R.symmF u7); let u31 := R.transF2 (R.symm 9 10 u28) u19; let u32 := of_f (fun u_h => c4209 u29 u24 u_h); let u33 := R.transF1 (R.symm 12 16 u32) u26; let u34 := R.transF1 u32 u0; let u35 := R.symm 20 4 (r4_1 hr4024 (R.symmF u15) (R.symmF u31) (R.symmF u0) (R.symmF u33) u1); let u36 := R.symm 17 4 (r4_2 hr4079 (R.symmF u8) (R.symmF u30) (R.symmF u2) (R.symmF u34) (R.symmF u3)); R.transC (R.symm 4 17 u36) u35 u14
  exact let u0 := hm3994; let u1 := hm4085; let u2 := hm4094; let u3 := hm4103; let u4 := hm4105; let u5 := hm4128; let u6 := hm4130; let u7 := hm4155; let u8 := hm4175; let u9 := of_f (fun u_h => c4285 u_h); let u10 := of_f (fun u_h => c4280 u9 u_h); let u11 := R.transF1 (R.symm 12 19 u9) (R.symmF u3); let u12 := R.transF1 (R.symm 12 19 u9) u2; let u13 := R.transF1 (R.symm 12 19 u9) u7; let u14 := R.transF1 (R.symm 3 19 u10) (R.symmF u0); let u15 := of_f (fun u_h => c4241 u_h u13 u11); let u16 := R.symm 14 4 (r4_4 hr4081 (R.symmF u6) (R.symmF u12) (R.symmF u14) (R.symmF u5) (R.symmF u4)); R.transC u16 (R.symm 5 14 u15) u1

theorem bad24_110 : ¬ PathGood 2 4 (codeToTourney 7 1102352) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1102352 c
  have hm3995 : R.eq 15 17 = false := hm2_of hnomono 0 6 2 rfl
  have hm4011 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4034 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4054 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4122 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm4222 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4060 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4083 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4186 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4018 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4031 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm4039 : R.eq 15 16 = false := hm2_of hnomono 0 6 1 rfl
  have hm4105 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4013 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4036 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4172 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4146 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4193 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4102 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4125 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4147 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4197 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4032 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4056 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4086 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4136 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4158 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4221 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4008 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4068 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4108 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4144 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4168 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4191 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4215 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm3998 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4017 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4073 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4089 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4093 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4128 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4148 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4156 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hr4057 : R.eq 15 17 = false → R.eq 15 2 = false → R.eq 15 4 = false → R.eq 17 2 = false → R.eq 17 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 0 6 2 1 3 rfl
  have hr4064 : R.eq 8 12 = false → R.eq 8 10 = false → R.eq 8 15 = false → R.eq 12 10 = false → R.eq 12 15 = false → R.eq 10 15 = false → False := hr4_of hnorain 4 2 5 0 6 rfl
  have hr4121 : R.eq 15 18 = false → R.eq 15 9 = false → R.eq 15 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 0 6 3 4 5 rfl
  have hr4126 : R.eq 9 14 = false → R.eq 9 10 = false → R.eq 9 15 = false → R.eq 14 10 = false → R.eq 14 15 = false → R.eq 10 15 = false → False := hr4_of hnorain 3 4 5 0 6 rfl
  have hr4165 : R.eq 15 16 = false → R.eq 15 4 = false → R.eq 15 5 = false → R.eq 16 4 = false → R.eq 16 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 0 6 1 3 2 rfl
  have hr4171 : R.eq 13 3 = false → R.eq 13 15 = false → R.eq 13 19 = false → R.eq 3 15 = false → R.eq 3 19 = false → R.eq 15 19 = false → False := hr4_of hnorain 5 3 0 6 4 rfl
  have hr4175 : R.eq 11 0 = false → R.eq 11 15 = false → R.eq 11 18 = false → R.eq 0 15 = false → R.eq 0 18 = false → R.eq 15 18 = false → False := hr4_of hnorain 5 1 0 6 3 rfl
  have hr4180 : R.eq 17 12 = false → R.eq 17 13 = false → R.eq 17 9 = false → R.eq 12 13 = false → R.eq 12 9 = false → R.eq 13 9 = false → False := hr4_of hnorain 6 2 5 3 4 rfl
  have hr4183 : R.eq 5 12 = false → R.eq 5 10 = false → R.eq 5 15 = false → R.eq 12 10 = false → R.eq 12 15 = false → R.eq 10 15 = false → False := hr4_of hnorain 3 2 5 0 6 rfl
  have hr4198 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 2 = false → R.eq 9 8 = false → R.eq 9 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 3 4 2 1 rfl
  have hr4200 : R.eq 5 12 = false → R.eq 5 20 = false → R.eq 5 19 = false → R.eq 12 20 = false → R.eq 12 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 3 2 5 6 4 rfl
  have hr4223 : R.eq 15 19 = false → R.eq 15 14 = false → R.eq 15 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 0 6 4 5 3 rfl
  have hr4063 : R.eq 13 9 = false → R.eq 13 6 = false → R.eq 13 15 = false → R.eq 9 6 = false → R.eq 9 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 5 3 4 0 6 rfl
  have hr4014 : R.eq 15 19 = false → R.eq 15 8 = false → R.eq 15 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 0 6 4 2 5 rfl
  have hr3992 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 20 18 = false → R.eq 20 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 4 5 6 3 0 rfl
  have hr4037 : R.eq 15 18 = false → R.eq 15 5 = false → R.eq 15 12 = false → R.eq 18 5 = false → R.eq 18 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 0 6 3 2 5 rfl
  have c4240 : R.eq 2 15 = false → R.eq 4 15 = false → R.eq 4 17 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4011; let u2 := hm4034; hr4057 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4245 : R.eq 8 10 = false → R.eq 8 15 = false → R.eq 12 15 = false → False := fun a0 a1 a2 => let u0 := hm4054; let u1 := hm4122; let u2 := hm4222; hr4064 u0 a0 a1 (R.symmF u2) a2 u1
  have c4283 : R.eq 9 15 = false → R.eq 14 15 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4060; let u1 := hm4083; let u2 := hm4186; hr4121 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4286 : R.eq 9 10 = false → R.eq 9 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4083; let u2 := hm4122; hr4126 u1 a0 a1 (R.symmF u0) a2 u2
  have c4317 : R.eq 4 15 = false → R.eq 5 15 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm4031; let u1 := hm4039; let u2 := hm4105; hr4165 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4322 : R.eq 3 19 = false → R.eq 13 15 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4036; let u2 := hm4172; hr4171 (R.symmF u2) a1 a2 u0 a0 u1
  have c4325 : R.eq 0 18 = false → R.eq 11 15 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm4060; let u1 := hm4146; let u2 := hm4193; hr4175 (R.symmF u1) a1 a2 u2 a0 u0
  have c4330 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4102; let u1 := hm4125; let u2 := hm4147; hr4180 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c4333 : R.eq 5 10 = false → R.eq 5 15 = false → R.eq 12 15 = false → False := fun a0 a1 a2 => let u0 := hm4122; let u1 := hm4197; let u2 := hm4222; hr4183 u1 a0 a1 (R.symmF u2) a2 u0
  have c4344 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4056; let u2 := hm4186; hr4198 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4346 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4086; let u1 := hm4136; let u2 := hm4197; hr4200 u2 a1 a0 u0 a2 (R.symmF u1)
  have c4364 : R.eq 13 15 = false → R.eq 14 15 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4158; let u2 := hm4221; hr4223 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4368 : R.eq 13 19 = true → False := fun a0 => let u0 := hm4008; let u1 := hm4032; let u2 := hm4036; let u3 := hm4054; let u4 := hm4068; let u5 := hm4102; let u6 := hm4108; let u7 := hm4125; let u8 := hm4144; let u9 := hm4168; let u10 := hm4191; let u11 := hm4197; let u12 := hm4215; let u13 := R.transF1 a0 u8; let u14 := R.transF2 (R.symm 13 19 a0) (R.symmF u2); let u15 := R.transF1 (R.symm 13 19 a0) u7; let u16 := R.transF1 (R.symm 13 19 a0) u0; let u17 := r4_4 hr4063 (R.symmF u5) (R.symmF u13) u14 (R.symmF u10) u6; let u18 := of_f (fun u_h => c4346 u16 u_h u15); let u19 := R.transF1 (R.symm 9 15 u17) u4; let u20 := R.transF1 (R.symm 9 15 u17) u1; let u21 := R.transF2 (R.symm 5 20 u18) (R.symmF u12); let u22 := R.symm 15 12 (r4_2 hr4014 u2 (R.symmF u20) (R.symmF u9) (R.symmF u15) u3); let u23 := of_f (fun u_h => c4317 u19 u_h u21); R.transC u23 (R.symm 12 15 u22) u11
  have c4369 : R.eq 13 15 = false → False := fun a0 => let u0 := hm3998; let u1 := hm4013; let u2 := hm4017; let u3 := hm4060; let u4 := hm4073; let u5 := hm4136; let u6 := hm4172; let u7 := of_t (fun u_h => c4368 u_h); let u8 := of_f (fun u_h => c4364 a0 u_h u7); let u9 := of_f (fun u_h => c4322 u_h a0 u7); let u10 := R.transF1 u8 u1; let u11 := R.transF2 (R.symm 14 15 u8) u3; let u12 := R.transF2 (R.symm 3 19 u9) u5; hr3992 u0 u11 (R.symmF u10) (R.symmF u2) (R.symmF u12) (R.symmF u4)
  exact let u0 := hm3995; let u1 := hm4008; let u2 := hm4032; let u3 := hm4054; let u4 := hm4056; let u5 := hm4060; let u6 := hm4068; let u7 := hm4089; let u8 := hm4093; let u9 := hm4102; let u10 := hm4122; let u11 := hm4125; let u12 := hm4128; let u13 := hm4148; let u14 := hm4156; let u15 := hm4186; let u16 := hm4193; let u17 := hm4197; let u18 := hm4221; let u19 := hm4222; let u20 := of_f (fun u_h => c4369 u_h); let u21 := R.transF1 (R.symm 13 15 u20) (R.symmF u18); let u22 := R.transF1 (R.symm 13 15 u20) u9; let u23 := R.transF1 (R.symm 13 15 u20) u1; let u24 := R.transF2 (R.symm 13 15 u20) u0; let u25 := R.transF1 (R.symm 13 15 u20) u11; let u26 := of_f (fun u_h => c4286 u_h u22 u21); let u27 := of_f (fun u_h => c4283 u22 u21 u_h); let u28 := of_f (fun u_h => c4333 u_h u23 u25); let u29 := R.symm 18 12 (r4_4 hr4037 u5 (R.symmF u23) (R.symmF u25) (R.symmF u8) u17); let u30 := R.transF2 (R.symm 9 10 u26) u19; let u31 := R.transF1 (R.symm 9 10 u26) u2; let u32 := R.transF1 (R.symm 14 18 u27) u14; let u33 := R.transF1 (R.symm 5 10 u28) u13; let u34 := R.transF1 (R.symm 12 18 u29) u3; let u35 := of_f (fun u_h => c4330 u30 u_h u24); let u36 := of_f (fun u_h => c4245 u31 u_h u25); let u37 := R.transF1 u26 u33; let u38 := R.transF1 (R.symm 9 17 u35) u6; let u39 := R.transF1 (R.symm 8 15 u36) u4; let u40 := of_f (fun u_h => c4344 u37 u_h u34); let u41 := of_f (fun u_h => c4240 u39 u_h u38); let u42 := R.transF1 (R.symm 2 18 u40) u7; let u43 := R.transF1 (R.symm 4 15 u41) (R.symmF u12); c4325 u42 u43 u32

theorem bad24_111 : ¬ PathGood 2 4 (codeToTourney 7 1069597) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1069597 c
  have hm4026 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm4028 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4064 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm4012 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4084 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm4180 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4034 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4126 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4134 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4016 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4048 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4120 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4037 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4115 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4151 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4014 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4101 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4145 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4013 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4164 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4167 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4007 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4178 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4198 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4081 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4184 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4009 : R.eq 3 15 = false := R.symmF (hm2_of hnomono 6 0 3 rfl)
  have hm4100 : R.eq 15 20 = false := R.symmF (hm2_of hnomono 5 6 0 rfl)
  have hm4137 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4199 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4083 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm3998 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4076 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4049 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4092 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4112 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4119 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm4146 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4170 : R.eq 0 15 = false := R.symmF (hm2_of hnomono 6 0 1 rfl)
  have hm4108 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4150 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4066 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4079 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4096 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4097 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4173 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4181 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm4192 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hr4040 : R.eq 16 4 = false → R.eq 16 9 = false → R.eq 16 8 = false → R.eq 4 9 = false → R.eq 4 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 6 1 3 4 2 rfl
  have hr4050 : R.eq 17 1 = false → R.eq 17 3 = false → R.eq 17 9 = false → R.eq 1 3 = false → R.eq 1 9 = false → R.eq 3 9 = false → False := hr4_of hnorain 6 2 0 3 4 rfl
  have hr4063 : R.eq 20 19 = false → R.eq 20 6 = false → R.eq 20 3 = false → R.eq 19 6 = false → R.eq 19 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 5 6 4 0 3 rfl
  have hr4065 : R.eq 20 19 = false → R.eq 20 7 = false → R.eq 20 4 = false → R.eq 19 7 = false → R.eq 19 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 5 6 4 1 3 rfl
  have hr4085 : R.eq 19 6 = false → R.eq 19 3 = false → R.eq 19 5 = false → R.eq 6 3 = false → R.eq 6 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 6 4 0 3 2 rfl
  have hr4103 : R.eq 9 8 = false → R.eq 9 1 = false → R.eq 9 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 3 4 2 0 1 rfl
  have hr4111 : R.eq 20 19 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 5 6 4 2 0 rfl
  have hr4118 : R.eq 19 14 = false → R.eq 19 10 = false → R.eq 19 3 = false → R.eq 14 10 = false → R.eq 14 3 = false → R.eq 10 3 = false → False := hr4_of hnorain 6 4 5 0 3 rfl
  have hr4141 : R.eq 20 18 = false → R.eq 20 9 = false → R.eq 20 6 = false → R.eq 18 9 = false → R.eq 18 6 = false → R.eq 9 6 = false → False := hr4_of hnorain 5 6 3 4 0 rfl
  have hr4142 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 4 5 3 2 0 rfl
  have hr4155 : R.eq 19 6 = false → R.eq 19 0 = false → R.eq 19 2 = false → R.eq 6 0 = false → R.eq 6 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 6 4 0 1 2 rfl
  have hr4165 : R.eq 20 15 = false → R.eq 20 3 = false → R.eq 20 9 = false → R.eq 15 3 = false → R.eq 15 9 = false → R.eq 3 9 = false → False := hr4_of hnorain 5 6 0 3 4 rfl
  have hr4172 : R.eq 17 12 = false → R.eq 17 10 = false → R.eq 17 3 = false → R.eq 12 10 = false → R.eq 12 3 = false → R.eq 10 3 = false → False := hr4_of hnorain 6 2 5 0 3 rfl
  have hr4177 : R.eq 20 18 = false → R.eq 20 5 = false → R.eq 20 1 = false → R.eq 18 5 = false → R.eq 18 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 6 3 2 0 rfl
  have hr4183 : R.eq 3 9 = false → R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 14 = false → R.eq 9 20 = false → R.eq 14 20 = false → False := hr4_of hnorain 0 3 4 5 6 rfl
  have hr3992 : R.eq 0 2 = false → R.eq 0 12 = false → R.eq 0 13 = false → R.eq 2 12 = false → R.eq 2 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 0 1 2 5 3 rfl
  have hr4022 : R.eq 20 19 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 5 6 4 0 1 rfl
  have hr4032 : R.eq 6 3 = false → R.eq 6 5 = false → R.eq 6 12 = false → R.eq 3 5 = false → R.eq 3 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 4 0 3 2 5 rfl
  have hr4010 : R.eq 19 6 = false → R.eq 19 0 = false → R.eq 19 4 = false → R.eq 6 0 = false → R.eq 6 4 = false → R.eq 0 4 = false → False := hr4_of hnorain 6 4 0 1 3 rfl
  have c4204 : R.eq 4 8 = false → R.eq 8 16 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4026; let u1 := hm4028; let u2 := hm4064; hr4040 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u1)
  have c4208 : R.eq 1 9 = false → R.eq 3 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4084; let u2 := hm4180; hr4050 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4215 : R.eq 3 19 = false → R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4126; let u2 := hm4134; hr4063 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4216 : R.eq 4 19 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4048; let u2 := hm4126; hr4065 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4226 : R.eq 3 19 = false → R.eq 5 6 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4120; let u2 := hm4134; hr4085 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4236 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 1 9 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4037; let u2 := hm4115; hr4103 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4242 : R.eq 1 19 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4037; let u1 := hm4126; let u2 := hm4151; hr4111 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4246 : R.eq 3 14 = false → R.eq 3 19 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4101; let u2 := hm4145; hr4118 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4264 : R.eq 6 18 = false → R.eq 6 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4164; let u2 := hm4167; hr4141 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4265 : R.eq 1 13 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4178; let u2 := hm4198; hr4142 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4273 : R.eq 0 19 = false → R.eq 2 6 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4081; let u1 := hm4134; let u2 := hm4184; hr4155 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4282 : R.eq 3 20 = false → R.eq 9 15 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4084; let u2 := hm4100; hr4165 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4287 : R.eq 3 12 = false → R.eq 3 17 = false → R.eq 10 17 = false → False := fun a0 a1 a2 => let u0 := hm4101; let u1 := hm4137; let u2 := hm4199; hr4172 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4291 : R.eq 1 18 = false → R.eq 1 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4083; let u2 := hm4178; hr4177 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4294 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4076; let u2 := hm4084; hr4183 u2 a0 a1 u1 a2 u0
  have c4309 : R.eq 9 20 = false → R.eq 18 19 = true → False := fun a0 a1 => let u0 := hm4034; let u1 := hm4049; let u2 := hm4081; let u3 := hm4092; let u4 := hm4112; let u5 := hm4115; let u6 := hm4119; let u7 := hm4120; let u8 := hm4134; let u9 := hm4146; let u10 := hm4164; let u11 := hm4167; let u12 := hm4170; let u13 := hm4178; let u14 := hm4180; let u15 := hm4198; let u16 := R.transF1 a1 u8; let u17 := of_f (fun u_h => c4264 u16 u_h a0); let u18 := R.transF1 (R.symm 6 20 u17) u0; let u19 := of_f (fun u_h => c4282 u18 u_h a0); let u20 := of_f (fun u_h => c4294 u_h u18 a0); let u21 := R.transF1 u19 u12; let u22 := R.transF1 (R.symm 3 14 u20) u14; let u23 := R.transF1 (R.symm 3 14 u20) (R.symmF u7); let u24 := of_f (fun u_h => c4265 u_h u22 u23); let u25 := R.transF1 (R.symm 1 13 u24) u5; let u26 := R.transF2 (R.symm 1 13 u24) (R.symmF u3); let u27 := R.transF1 (R.symm 1 13 u24) (R.symmF u9); let u28 := of_f (fun u_h => c4236 u_h u21 u26); let u29 := r4_1 hr3992 u2 u25 u6 u27 u4; R.transC (R.symm 0 8 u28) u29 u1
  have c4310 : R.eq 9 20 = true → False := fun a0 => let u0 := hm4028; let u1 := hm4064; let u2 := hm4084; let u3 := hm4108; let u4 := hm4115; let u5 := hm4126; let u6 := hm4134; let u7 := hm4150; let u8 := hm4151; let u9 := hm4167; let u10 := hm4180; let u11 := hm4184; let u12 := R.transF1 (R.symm 9 20 a0) u2; let u13 := R.transF1 (R.symm 9 20 a0) u9; let u14 := R.transF1 (R.symm 9 20 a0) u1; let u15 := R.transF1 (R.symm 9 20 a0) u3; let u16 := R.transF1 (R.symm 9 20 a0) u0; let u17 := of_f (fun u_h => c4215 u_h u12 u13); let u18 := of_f (fun u_h => c4216 u_h u14 u15); let u19 := R.transF1 (R.symm 3 19 u17) u10; let u20 := of_f (fun u_h => c4242 u19 u_h u16); let u21 := R.transF1 (R.symm 4 19 u18) u7; let u22 := R.transF1 (R.symm 1 20 u20) u4; hr4022 (R.symmF u5) (R.symmF u13) (R.symmF u22) (R.symmF u6) (R.symmF u21) (R.symmF u11)
  have c4312 : R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 _ => let u0 := hm4049; let u1 := hm4081; let u2 := hm4092; let u3 := hm4112; let u4 := hm4115; let u5 := hm4119; let u6 := hm4120; let u7 := hm4146; let u8 := hm4170; let u9 := hm4178; let u10 := hm4180; let u11 := hm4198; let u12 := of_t (fun u_h => c4310 u_h); let u13 := of_f (fun u_h => c4294 u_h a0 u12); let u14 := of_f (fun u_h => c4282 a0 u_h u12); let u15 := R.transF1 (R.symm 3 14 u13) u10; let u16 := R.transF1 (R.symm 3 14 u13) (R.symmF u6); let u17 := R.transF1 u14 u8; let u18 := of_f (fun u_h => c4265 u_h u15 u16); let u19 := R.transF1 (R.symm 1 13 u18) u4; let u20 := R.transF2 (R.symm 1 13 u18) (R.symmF u2); let u21 := R.transF1 (R.symm 1 13 u18) (R.symmF u7); let u22 := of_f (fun u_h => c4236 u_h u17 u20); let u23 := r4_1 hr3992 u1 u19 u5 u21 u3; R.transC (R.symm 0 8 u22) u23 u0
  have c4313 : R.eq 6 20 = false → False := fun a0 => let u0 := hm3998; let u1 := hm4034; let u2 := hm4049; let u3 := hm4064; let u4 := hm4066; let u5 := hm4079; let u6 := hm4083; let u7 := hm4084; let u8 := hm4096; let u9 := hm4097; let u10 := hm4119; let u11 := hm4120; let u12 := hm4126; let u13 := hm4134; let u14 := hm4145; let u15 := hm4150; let u16 := hm4151; let u17 := hm4164; let u18 := hm4167; let u19 := hm4173; let u20 := hm4178; let u21 := hm4180; let u22 := hm4181; let u23 := hm4184; let u24 := hm4192; let u25 := hm4199; let u26 := of_t (fun u_h => c4310 u_h); let u27 := of_t (fun u_h => c4309 u26 u_h); let u28 := of_f (fun u_h => c4312 u_h a0); let u29 := of_f (fun u_h => c4264 u_h a0 u26); let u30 := R.transF2 (R.symm 3 20 u28) (R.symmF u12); let u31 := R.transF1 (R.symm 3 20 u28) u21; let u32 := R.transF2 (R.symm 3 20 u28) (R.symmF u0); let u33 := R.transF2 (R.symm 3 20 u28) (R.symmF u22); let u34 := R.transF1 (R.symm 3 20 u28) (R.symmF u11); let u35 := R.transF2 (R.symm 3 20 u28) (R.symmF u5); let u36 := R.transF1 u29 u6; let u37 := of_f (fun u_h => c4291 u_h u31 u34); let u38 := of_f (fun u_h => c4246 u32 u30 u_h); let u39 := of_f (fun u_h => c4287 u35 u33 u_h); let u40 := r4_2 hr4032 (R.symmF u1) (R.symmF u36) u11 u35 u19; let u41 := of_f (fun u_h => c4226 u30 u36 u_h); let u42 := R.transF2 (R.symm 1 18 u37) u27; let u43 := R.transF2 (R.symm 1 18 u37) (R.symmF u17); let u44 := R.transF1 (R.symm 10 19 u38) u9; let u45 := R.trans 17 10 19 (R.symm 10 17 u39) u38; let u46 := R.transF1 u40 u10; let u47 := R.transF2 (R.symm 6 12 u40) (R.symmF u2); let u48 := R.transF1 (R.symm 5 19 u41) u8; let u49 := of_f (fun u_h => c4242 u42 u31 u_h); let u50 := of_f (fun u_h => c4208 u43 u33 u_h); let u51 := R.symm 6 4 (r4_4 hr4010 (R.symmF u13) (R.symmF u44) (R.symmF u48) (R.symmF u23) u15); let u52 := of_f (fun u_h => c4273 u44 u46 u_h); let u53 := R.transF2 (R.symm 4 6 u51) u47; let u54 := R.transF2 (R.symm 8 20 u49) (R.symmF u24); let u55 := R.trans 9 17 19 u50 u45; let u56 := R.transF1 (R.symm 2 19 u52) (R.symmF u4); let u57 := of_f (fun u_h => c4204 u53 u54 u_h); R.transC (R.symm 9 16 u57) u55 u56
  exact let u0 := hm4034; let u1 := hm4049; let u2 := hm4081; let u3 := hm4092; let u4 := hm4112; let u5 := hm4115; let u6 := hm4119; let u7 := hm4120; let u8 := hm4146; let u9 := hm4170; let u10 := hm4178; let u11 := hm4180; let u12 := hm4198; let u13 := of_t (fun u_h => c4310 u_h); let u14 := of_f (fun u_h => c4313 u_h); let u15 := R.transF1 (R.symm 6 20 u14) u0; let u16 := of_f (fun u_h => c4294 u_h u15 u13); let u17 := of_f (fun u_h => c4282 u15 u_h u13); let u18 := R.transF1 (R.symm 3 14 u16) u11; let u19 := R.transF1 (R.symm 3 14 u16) (R.symmF u7); let u20 := R.transF1 u17 u9; let u21 := of_f (fun u_h => c4265 u_h u18 u19); let u22 := R.transF1 (R.symm 1 13 u21) u5; let u23 := R.transF2 (R.symm 1 13 u21) (R.symmF u3); let u24 := R.transF1 (R.symm 1 13 u21) (R.symmF u8); let u25 := r4_1 hr3992 u2 u22 u6 u24 u4; let u26 := of_f (fun u_h => c4236 u_h u20 u23); R.transC (R.symm 0 8 u26) u25 u1

theorem bad24_112 : ¬ PathGood 2 4 (codeToTourney 7 1135105) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1135105 c
  have hm3995 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4066 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4122 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4091 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm4149 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4068 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4082 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4096 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4025 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4033 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4141 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4102 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4129 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4176 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4056 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4124 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4076 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4077 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm3993 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4006 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4037 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4023 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4116 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4009 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4032 : R.eq 15 16 = false := R.symmF (hm2_of hnomono 1 6 0 rfl)
  have hm4039 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4070 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4087 : R.eq 15 20 = false := R.symmF (hm2_of hnomono 5 6 0 rfl)
  have hm4099 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4106 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4114 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4127 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4144 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm4145 : R.eq 0 15 = false := R.symmF (hm2_of hnomono 6 0 1 rfl)
  have hm4164 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4181 : R.eq 0 16 = false := hm2_of hnomono 0 1 6 rfl
  have hm4004 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4054 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4101 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4157 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hr4040 : R.eq 9 14 = false → R.eq 9 11 = false → R.eq 9 16 = false → R.eq 14 11 = false → R.eq 14 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 3 4 5 1 6 rfl
  have hr4069 : R.eq 5 12 = false → R.eq 5 11 = false → R.eq 5 16 = false → R.eq 12 11 = false → R.eq 12 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 3 2 5 1 6 rfl
  have hr4113 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 16 = false → R.eq 9 7 = false → R.eq 9 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 5 3 4 1 6 rfl
  have hr4131 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 3 4 2 0 rfl
  have hr4136 : R.eq 14 13 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 4 5 3 0 1 rfl
  have hr4140 : R.eq 16 19 = false → R.eq 16 14 = false → R.eq 16 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 1 6 4 5 3 rfl
  have hr4158 : R.eq 16 18 = false → R.eq 16 5 = false → R.eq 16 12 = false → R.eq 18 5 = false → R.eq 18 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 1 6 3 2 5 rfl
  have hr4169 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 20 18 = false → R.eq 20 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 4 5 6 3 1 rfl
  have hr4170 : R.eq 13 4 = false → R.eq 13 16 = false → R.eq 13 19 = false → R.eq 4 16 = false → R.eq 4 19 = false → R.eq 16 19 = false → False := hr4_of hnorain 5 3 1 6 4 rfl
  have hr4058 : R.eq 13 9 = false → R.eq 13 6 = false → R.eq 13 0 = false → R.eq 9 6 = false → R.eq 9 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 5 3 4 0 1 rfl
  have hr4027 : R.eq 16 19 = false → R.eq 16 8 = false → R.eq 16 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 1 6 4 2 5 rfl
  have hr4015 : R.eq 12 20 = false → R.eq 12 15 = false → R.eq 12 0 = false → R.eq 20 15 = false → R.eq 20 0 = false → R.eq 15 0 = false → False := hr4_of hnorain 2 5 6 0 1 rfl
  have hr4062 : R.eq 16 18 = false → R.eq 16 9 = false → R.eq 16 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 1 6 3 4 5 rfl
  have c4192 : R.eq 9 11 = false → R.eq 9 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4066; let u2 := hm4122; hr4040 u1 a0 a1 (R.symmF u2) a2 u0
  have c4209 : R.eq 5 11 = false → R.eq 5 16 = false → R.eq 12 16 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4091; let u2 := hm4149; hr4069 u2 a0 a1 (R.symmF u1) a2 u0
  have c4237 : R.eq 7 13 = false → R.eq 9 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4068; let u1 := hm4082; let u2 := hm4096; hr4113 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4247 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4033; let u2 := hm4141; hr4131 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4252 : R.eq 0 13 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4102; let u1 := hm4129; let u2 := hm4176; hr4136 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4256 : R.eq 13 16 = false → R.eq 14 16 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4056; let u1 := hm4124; let u2 := hm4176; hr4140 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4269 : R.eq 5 16 = false → R.eq 12 16 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4076; let u1 := hm4077; let u2 := hm4149; hr4158 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4278 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4006; let u2 := hm4037; hr4169 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4279 : R.eq 4 19 = false → R.eq 13 16 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4056; let u2 := hm4116; hr4170 (R.symmF u2) a1 a2 u0 a0 u1
  have c4292 : R.eq 13 19 = true → False := fun a0 => let u0 := hm4009; let u1 := hm4025; let u2 := hm4032; let u3 := hm4039; let u4 := hm4056; let u5 := hm4070; let u6 := hm4082; let u7 := hm4087; let u8 := hm4099; let u9 := hm4106; let u10 := hm4114; let u11 := hm4127; let u12 := hm4144; let u13 := hm4145; let u14 := hm4164; let u15 := hm4181; let u16 := R.transF2 (R.symm 13 19 a0) u9; let u17 := R.transF1 a0 u10; let u18 := R.transF1 (R.symm 13 19 a0) u8; let u19 := R.transF1 a0 u0; let u20 := R.transF2 (R.symm 13 19 a0) (R.symmF u4); let u21 := of_f (fun u_h => c4237 u19 u_h u20); let u22 := R.transF1 u21 u15; let u23 := R.transF1 (R.symm 9 16 u21) u1; let u24 := R.symm 13 0 (r4_2 hr4058 (R.symmF u6) (R.symmF u17) (R.symmF u12) (R.symmF u22) (R.symmF u14)); let u25 := R.symm 16 12 (r4_2 hr4027 u4 (R.symmF u23) (R.symmF u11) (R.symmF u18) u3); let u26 := R.transF2 (R.symm 0 13 u24) u16; let u27 := R.transF2 (R.symm 0 13 u24) (R.symmF u8); let u28 := R.transF2 (R.symm 12 16 u25) (R.symmF u2); hr4015 u5 u28 (R.symmF u27) (R.symmF u7) (R.symmF u26) (R.symmF u13)
  have c4293 : R.eq 13 16 = false → False := fun a0 => let u0 := hm4023; let u1 := hm4077; let u2 := hm4106; let u3 := hm4176; let u4 := of_t (fun u_h => c4292 u_h); let u5 := of_f (fun u_h => c4256 a0 u_h u4); let u6 := of_f (fun u_h => c4279 u_h a0 u4); let u7 := R.transF2 (R.symm 14 16 u5) u1; let u8 := R.transF1 u5 u0; let u9 := R.transF2 (R.symm 4 19 u6) u2; c4278 u8 u9 u7
  exact let u0 := hm4004; let u1 := hm4039; let u2 := hm4054; let u3 := hm4066; let u4 := hm4077; let u5 := hm4082; let u6 := hm4091; let u7 := hm4099; let u8 := hm4101; let u9 := hm4122; let u10 := hm4141; let u11 := hm4149; let u12 := hm4157; let u13 := hm4176; let u14 := hm4181; let u15 := of_f (fun u_h => c4293 u_h); let u16 := R.transF1 u15 u14; let u17 := R.transF1 (R.symm 13 16 u15) (R.symmF u13); let u18 := R.transF1 (R.symm 13 16 u15) u0; let u19 := R.transF1 (R.symm 13 16 u15) u5; let u20 := R.transF1 (R.symm 13 16 u15) u7; let u21 := of_f (fun u_h => c4209 u_h u18 u20); let u22 := R.symm 18 14 (r4_4 hr4062 u4 (R.symmF u19) (R.symmF u17) (R.symmF u10) u3); let u23 := of_f (fun u_h => c4192 u_h u19 u17); let u24 := of_f (fun u_h => c4269 u18 u20 u_h); let u25 := R.transF1 (R.symm 5 11 u21) u12; let u26 := R.transF1 u22 u2; let u27 := R.transF1 u23 u25; let u28 := R.transF1 (R.symm 12 18 u24) u1; let u29 := of_f (fun u_h => c4252 u16 u_h u26); let u30 := of_f (fun u_h => c4247 u27 u_h u28); let u31 := R.trans 0 14 18 u29 u22; R.transC u31 (R.symm 1 18 u30) u8

theorem bad24_113 : ¬ PathGood 2 4 (codeToTourney 7 1135106) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1135106 c
  have hm3998 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4074 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4139 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4023 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4066 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4130 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4141 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4197 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4076 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4093 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4106 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4009 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4041 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4078 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4001 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4146 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4083 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4084 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4174 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm3996 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4012 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4025 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4043 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4110 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4121 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4007 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4064 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4113 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4131 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4148 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4161 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm4164 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4182 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hr4044 : R.eq 9 14 = false → R.eq 9 11 = false → R.eq 9 16 = false → R.eq 14 11 = false → R.eq 14 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 3 4 5 1 6 rfl
  have hr4165 : R.eq 16 19 = false → R.eq 16 14 = false → R.eq 16 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 1 6 4 5 3 rfl
  have hr4153 : R.eq 4 16 = false → R.eq 4 19 = false → R.eq 4 14 = false → R.eq 16 19 = false → R.eq 16 14 = false → R.eq 19 14 = false → False := hr4_of hnorain 3 1 6 4 5 rfl
  have hr4127 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 16 = false → R.eq 9 7 = false → R.eq 9 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 5 3 4 1 6 rfl
  have hr4151 : R.eq 12 20 = false → R.eq 12 18 = false → R.eq 12 4 = false → R.eq 20 18 = false → R.eq 20 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 2 5 6 3 1 rfl
  have hr4167 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 3 4 1 0 rfl
  have hr4172 : R.eq 4 16 = false → R.eq 4 19 = false → R.eq 4 8 = false → R.eq 16 19 = false → R.eq 16 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 3 1 6 4 2 rfl
  have hr4181 : R.eq 16 18 = false → R.eq 16 5 = false → R.eq 16 12 = false → R.eq 18 5 = false → R.eq 18 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 1 6 3 2 5 rfl
  have hr4191 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 20 18 = false → R.eq 20 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 4 5 6 3 1 rfl
  have hr4192 : R.eq 13 4 = false → R.eq 13 16 = false → R.eq 13 19 = false → R.eq 4 16 = false → R.eq 4 19 = false → R.eq 16 19 = false → False := hr4_of hnorain 5 3 1 6 4 rfl
  have hr4027 : R.eq 16 19 = false → R.eq 16 8 = false → R.eq 16 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 1 6 4 2 5 rfl
  have hr4069 : R.eq 16 18 = false → R.eq 16 9 = false → R.eq 16 14 = false → R.eq 18 9 = false → R.eq 18 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 1 6 3 4 5 rfl
  have hr4099 : R.eq 14 13 = false → R.eq 14 3 = false → R.eq 14 1 = false → R.eq 13 3 = false → R.eq 13 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 4 5 3 0 2 rfl
  have c4209 : R.eq 9 11 = false → R.eq 9 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4074; let u2 := hm4139; hr4044 u1 a0 a1 (R.symmF u2) a2 u0
  have c4234 : R.eq 4 14 = false → R.eq 13 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4066; let u2 := hm4130; let u3 := hm4141; let u4 := hm4197; let u5 := R.symm 19 13 (r4_4 hr4165 u1 (R.symmF a2) (R.symmF a1) (R.symmF u3) (R.symmF u4)); let u6 := R.transF1 (R.symm 13 19 u5) u2; hr4153 u0 u6 a0 u1 (R.symmF a2) (R.symmF u3)
  have c4264 : R.eq 7 13 = false → R.eq 9 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4076; let u1 := hm4093; let u2 := hm4106; hr4127 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4277 : R.eq 4 12 = false → R.eq 4 20 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4041; let u2 := hm4078; hr4151 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4288 : R.eq 13 16 = false → R.eq 14 16 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4066; let u1 := hm4141; let u2 := hm4197; hr4165 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4290 : R.eq 0 9 = false → R.eq 0 13 = false → R.eq 7 13 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4093; let u2 := hm4106; hr4167 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4294 : R.eq 4 8 = false → R.eq 4 19 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4066; let u2 := hm4146; hr4172 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c4302 : R.eq 5 16 = false → R.eq 12 16 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4083; let u1 := hm4084; let u2 := hm4174; hr4181 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4310 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4009; let u2 := hm4041; hr4191 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4311 : R.eq 4 19 = false → R.eq 13 16 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4066; let u2 := hm4130; hr4192 (R.symmF u2) a1 a2 u0 a0 u1
  have c4321 : R.eq 13 19 = true → False := fun a0 => let u0 := hm3996; let u1 := hm4012; let u2 := hm4025; let u3 := hm4043; let u4 := hm4066; let u5 := hm4074; let u6 := hm4084; let u7 := hm4110; let u8 := hm4130; let u9 := hm4146; let u10 := hm4197; let u11 := R.transF1 (R.symm 13 19 a0) u7; let u12 := R.transF1 (R.symm 13 19 a0) u8; let u13 := R.transF1 a0 u1; let u14 := R.transF2 (R.symm 13 19 a0) (R.symmF u4); let u15 := of_f (fun u_h => c4264 u13 u_h u14); let u16 := R.transF1 (R.symm 9 16 u15) (R.symmF u5); let u17 := R.transF1 (R.symm 9 16 u15) u2; let u18 := of_f (fun u_h => c4234 u_h u14 u16); let u19 := of_f (fun u_h => c4294 u_h u12 u17); let u20 := R.symm 16 12 (r4_2 hr4027 u4 (R.symmF u17) (R.symmF u9) (R.symmF u11) u3); let u21 := R.transF2 (R.symm 4 14 u18) u0; let u22 := R.transF2 (R.symm 4 8 u19) u3; let u23 := R.transF2 (R.symm 12 16 u20) u6; c4277 u22 u21 u23
  have c4322 : R.eq 13 16 = false → False := fun a0 => let u0 := hm4023; let u1 := hm4084; let u2 := hm4121; let u3 := hm4197; let u4 := of_t (fun u_h => c4321 u_h); let u5 := of_f (fun u_h => c4288 a0 u_h u4); let u6 := of_f (fun u_h => c4311 u_h a0 u4); let u7 := R.transF2 (R.symm 14 16 u5) u1; let u8 := R.transF1 u5 u0; let u9 := R.transF2 (R.symm 4 19 u6) u2; c4310 u8 u9 u7
  exact let u0 := hm4007; let u1 := hm4064; let u2 := hm4074; let u3 := hm4076; let u4 := hm4084; let u5 := hm4093; let u6 := hm4110; let u7 := hm4113; let u8 := hm4131; let u9 := hm4139; let u10 := hm4148; let u11 := hm4161; let u12 := hm4164; let u13 := hm4182; let u14 := hm4197; let u15 := of_f (fun u_h => c4322 u_h); let u16 := R.transF1 (R.symm 13 16 u15) (R.symmF u14); let u17 := R.transF1 (R.symm 13 16 u15) u5; let u18 := R.transF1 u15 u3; let u19 := R.transF1 (R.symm 13 16 u15) u0; let u20 := R.transF1 (R.symm 13 16 u15) u6; let u21 := of_f (fun u_h => c4209 u_h u17 u16); let u22 := R.symm 18 14 (r4_4 hr4069 u4 (R.symmF u17) (R.symmF u16) (R.symmF u12) u2); let u23 := of_f (fun u_h => c4302 u19 u20 u_h); let u24 := R.transF1 u21 u8; let u25 := R.transF1 u22 u1; let u26 := R.transF1 (R.symm 12 18 u23) u11; let u27 := of_f (fun u_h => c4290 u24 u_h u18); let u28 := R.transF1 u22 u26; let u29 := R.transF1 (R.symm 0 13 u27) (R.symmF u7); hr4099 (R.symmF u14) (R.symmF u25) (R.symmF u28) (R.symmF u10) (R.symmF u29) (R.symmF u13)

theorem bad24_114 : ¬ PathGood 2 4 (codeToTourney 7 1135112) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1135112 c
  have hm4000 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4080 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm4148 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm4111 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm4191 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4012 : R.eq 3 15 = false := R.symmF (hm2_of hnomono 6 0 3 rfl)
  have hm4040 : R.eq 15 16 = false := R.symmF (hm2_of hnomono 1 6 0 rfl)
  have hm4124 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4083 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4091 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4095 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4103 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm4115 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm4031 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm4042 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4176 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm4068 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4150 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4217 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm4085 : R.eq 12 20 = false := hm2_of hnomono 2 5 6 rfl
  have hm4129 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm3997 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4015 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4046 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4029 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4137 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4005 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4121 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4011 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4018 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4047 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4092 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm4108 : R.eq 15 20 = false := R.symmF (hm2_of hnomono 5 6 0 rfl)
  have hm4119 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4155 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4138 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4198 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4203 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hr4048 : R.eq 9 14 = false → R.eq 9 11 = false → R.eq 9 16 = false → R.eq 14 11 = false → R.eq 14 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 3 4 5 1 6 rfl
  have hr4084 : R.eq 5 12 = false → R.eq 5 11 = false → R.eq 5 16 = false → R.eq 12 11 = false → R.eq 12 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 3 2 5 1 6 rfl
  have hr4099 : R.eq 16 15 = false → R.eq 16 3 = false → R.eq 16 5 = false → R.eq 15 3 = false → R.eq 15 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 1 6 0 3 2 rfl
  have hr4126 : R.eq 7 16 = false → R.eq 7 18 = false → R.eq 7 5 = false → R.eq 16 18 = false → R.eq 16 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 4 1 6 3 2 rfl
  have hr4132 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 16 = false → R.eq 9 7 = false → R.eq 9 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 5 3 4 1 6 rfl
  have hr4163 : R.eq 18 9 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 9 8 = false → R.eq 9 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 3 4 2 0 rfl
  have hr4175 : R.eq 16 19 = false → R.eq 16 14 = false → R.eq 16 13 = false → R.eq 19 14 = false → R.eq 19 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 1 6 4 5 3 rfl
  have hr4196 : R.eq 5 12 = false → R.eq 5 20 = false → R.eq 5 19 = false → R.eq 12 20 = false → R.eq 12 19 = false → R.eq 20 19 = false → False := hr4_of hnorain 3 2 5 6 4 rfl
  have hr4199 : R.eq 16 18 = false → R.eq 16 5 = false → R.eq 16 12 = false → R.eq 18 5 = false → R.eq 18 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 1 6 3 2 5 rfl
  have hr4212 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 4 = false → R.eq 20 18 = false → R.eq 20 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 4 5 6 3 1 rfl
  have hr4213 : R.eq 13 4 = false → R.eq 13 16 = false → R.eq 13 19 = false → R.eq 4 16 = false → R.eq 4 19 = false → R.eq 16 19 = false → False := hr4_of hnorain 5 3 1 6 4 rfl
  have hr4214 : R.eq 7 0 = false → R.eq 7 3 = false → R.eq 7 5 = false → R.eq 0 3 = false → R.eq 0 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 4 1 0 3 2 rfl
  have hr4033 : R.eq 16 19 = false → R.eq 16 8 = false → R.eq 16 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 1 6 4 2 5 rfl
  have c4230 : R.eq 9 11 = false → R.eq 9 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4080; let u2 := hm4148; hr4048 u1 a0 a1 (R.symmF u2) a2 u0
  have c4253 : R.eq 5 11 = false → R.eq 5 16 = false → R.eq 12 16 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4111; let u2 := hm4191; hr4084 u2 a0 a1 (R.symmF u1) a2 u0
  have c4263 : R.eq 3 16 = false → R.eq 5 15 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4040; let u2 := hm4124; hr4099 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4281 : R.eq 5 7 = false → R.eq 7 18 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm4083; let u1 := hm4091; let u2 := hm4095; hr4126 u0 a1 (R.symmF a0) u2 (R.symmF a2) (R.symmF u1)
  have c4286 : R.eq 7 13 = false → R.eq 9 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4083; let u1 := hm4103; let u2 := hm4115; hr4132 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4308 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4031; let u1 := hm4042; let u2 := hm4176; hr4163 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4320 : R.eq 13 16 = false → R.eq 14 16 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4068; let u1 := hm4150; let u2 := hm4217; hr4175 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4338 : R.eq 5 19 = false → R.eq 5 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4085; let u1 := hm4129; let u2 := hm4191; hr4196 u2 a1 a0 u0 a2 (R.symmF u1)
  have c4340 : R.eq 5 16 = false → R.eq 12 16 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4091; let u1 := hm4095; let u2 := hm4191; hr4199 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4351 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4015; let u2 := hm4046; hr4212 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4352 : R.eq 4 19 = false → R.eq 13 16 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4029; let u1 := hm4068; let u2 := hm4137; hr4213 (R.symmF u2) a1 a2 u0 a0 u1
  have c4353 : R.eq 0 5 = false → R.eq 3 7 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4121; let u2 := hm4124; hr4214 (R.symmF u0) (R.symmF a1) (R.symmF a2) u1 a0 u2
  have c4361 : R.eq 13 19 = true → False := fun a0 => let u0 := hm4011; let u1 := hm4018; let u2 := hm4031; let u3 := hm4047; let u4 := hm4068; let u5 := hm4092; let u6 := hm4108; let u7 := hm4119; let u8 := hm4124; let u9 := hm4155; let u10 := hm4191; let u11 := R.transF1 (R.symm 13 19 a0) u7; let u12 := R.transF1 a0 u1; let u13 := R.transF1 (R.symm 13 19 a0) u0; let u14 := R.transF2 (R.symm 13 19 a0) (R.symmF u4); let u15 := of_f (fun u_h => c4286 u12 u_h u14); let u16 := of_f (fun u_h => c4338 u13 u_h u11); let u17 := R.transF1 (R.symm 9 16 u15) u5; let u18 := R.transF1 (R.symm 9 16 u15) u2; let u19 := R.transF2 (R.symm 5 20 u16) (R.symmF u6); let u20 := R.symm 16 12 (r4_2 hr4033 u4 (R.symmF u18) (R.symmF u9) (R.symmF u11) u3); let u21 := of_f (fun u_h => c4263 u17 u19 u_h); R.transC u21 (R.symm 12 16 u20) u10
  have c4362 : R.eq 13 16 = false → False := fun a0 => let u0 := hm4029; let u1 := hm4095; let u2 := hm4129; let u3 := hm4217; let u4 := of_t (fun u_h => c4361 u_h); let u5 := of_f (fun u_h => c4320 a0 u_h u4); let u6 := of_f (fun u_h => c4352 u_h a0 u4); let u7 := R.transF2 (R.symm 14 16 u5) u1; let u8 := R.transF1 u5 u0; let u9 := R.transF2 (R.symm 4 19 u6) u2; c4351 u8 u9 u7
  exact let u0 := hm4011; let u1 := hm4047; let u2 := hm4080; let u3 := hm4103; let u4 := hm4111; let u5 := hm4115; let u6 := hm4119; let u7 := hm4138; let u8 := hm4148; let u9 := hm4176; let u10 := hm4191; let u11 := hm4198; let u12 := hm4203; let u13 := hm4217; let u14 := of_f (fun u_h => c4362 u_h); let u15 := R.transF1 (R.symm 13 16 u14) (R.symmF u13); let u16 := R.transF1 (R.symm 13 16 u14) u3; let u17 := R.transF1 (R.symm 13 16 u14) u0; let u18 := R.transF1 (R.symm 13 16 u14) u6; let u19 := of_f (fun u_h => c4230 u_h u16 u15); let u20 := of_f (fun u_h => c4253 u_h u17 u18); let u21 := of_f (fun u_h => c4340 u17 u18 u_h); let u22 := R.transF1 (R.symm 9 11 u19) u5; let u23 := R.transF1 u20 u7; let u24 := R.transF1 (R.symm 5 11 u20) u11; let u25 := R.transF2 (R.symm 5 11 u20) (R.symmF u22); let u26 := R.transF1 (R.symm 12 18 u21) u1; let u27 := of_f (fun u_h => c4353 u23 u_h u25); let u28 := R.transF1 u19 u24; let u29 := of_f (fun u_h => c4281 u25 u_h u17); let u30 := R.transF1 (R.symm 3 7 u27) u12; let u31 := of_f (fun u_h => c4308 u28 u_h u26); R.transC u31 (R.symm 7 18 u29) u30

theorem bad24_115 : ¬ PathGood 2 4 (codeToTourney 7 1073425) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1073425 c
  have hm4007 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4036 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4060 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm4061 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4021 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4095 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm4150 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm4003 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4072 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm4097 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4034 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4089 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4107 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4023 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4069 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4147 : R.eq 13 20 = false := hm2_of hnomono 3 5 6 rfl
  have hm3996 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4006 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4048 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4062 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4078 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4093 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4094 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4117 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4128 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4135 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4146 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4074 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4104 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4124 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4125 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4005 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4028 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4075 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hr4017 : R.eq 5 8 = false → R.eq 5 14 = false → R.eq 5 10 = false → R.eq 8 14 = false → R.eq 8 10 = false → R.eq 14 10 = false → False := hr4_of hnorain 3 2 4 5 0 rfl
  have hr4038 : R.eq 18 5 = false → R.eq 18 8 = false → R.eq 18 14 = false → R.eq 5 8 = false → R.eq 5 14 = false → R.eq 8 14 = false → False := hr4_of hnorain 6 3 2 4 5 rfl
  have hr4049 : R.eq 20 17 = false → R.eq 20 8 = false → R.eq 20 9 = false → R.eq 17 8 = false → R.eq 17 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 5 6 2 4 3 rfl
  have hr4051 : R.eq 14 12 = false → R.eq 14 2 = false → R.eq 14 4 = false → R.eq 12 2 = false → R.eq 12 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 4 5 2 1 3 rfl
  have hr4063 : R.eq 18 13 = false → R.eq 18 12 = false → R.eq 18 8 = false → R.eq 13 12 = false → R.eq 13 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 6 3 5 2 4 rfl
  have hr4076 : R.eq 20 17 = false → R.eq 20 2 = false → R.eq 20 4 = false → R.eq 17 2 = false → R.eq 17 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 5 6 2 1 3 rfl
  have hr4137 : R.eq 8 9 = false → R.eq 8 13 = false → R.eq 8 20 = false → R.eq 9 13 = false → R.eq 9 20 = false → R.eq 13 20 = false → False := hr4_of hnorain 2 4 3 5 6 rfl
  have hr3992 : R.eq 5 8 = false → R.eq 5 14 = false → R.eq 5 20 = false → R.eq 8 14 = false → R.eq 8 20 = false → R.eq 14 20 = false → False := hr4_of hnorain 3 2 4 5 6 rfl
  have hr3993 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 3 = false → R.eq 20 18 = false → R.eq 20 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 4 5 6 3 0 rfl
  have hr4011 : R.eq 14 12 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 5 2 0 1 rfl
  have hr3995 : R.eq 20 19 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 5 6 4 3 2 rfl
  have hr4073 : R.eq 9 5 = false → R.eq 9 1 = false → R.eq 9 0 = false → R.eq 5 1 = false → R.eq 5 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 3 2 0 1 rfl
  have c4167 : R.eq 5 10 = false → R.eq 8 10 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4036; let u2 := hm4060; hr4017 u1 a2 a0 u2 a1 (R.symmF u0)
  have c4173 : R.eq 5 14 = false → R.eq 8 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4060; let u2 := hm4061; hr4038 (R.symmF u2) (R.symmF a1) (R.symmF a2) u0 a0 u1
  have c4181 : R.eq 8 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4095; let u2 := hm4150; hr4049 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4183 : R.eq 2 14 = false → R.eq 4 12 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4072; let u2 := hm4097; hr4051 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4190 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4089; let u2 := hm4107; hr4063 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4196 : R.eq 2 20 = false → R.eq 4 17 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4023; let u2 := hm4150; hr4076 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4235 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4069; let u2 := hm4147; hr4137 u0 a0 a1 u1 a2 u2
  have c4247 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4006; let u2 := hm4036; let u3 := hm4060; let u4 := hm4061; let u5 := r4_4 hr3992 u2 a0 a1 u3 u0; let u6 := R.transF2 (R.symm 8 20 u5) (R.symmF u1); c4173 a0 u6 a2
  have c4255 : R.eq 9 20 = true → R.eq 4 14 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4006; let u2 := hm4021; let u3 := hm4036; let u4 := hm4048; let u5 := hm4060; let u6 := hm4062; let u7 := hm4072; let u8 := hm4078; let u9 := hm4093; let u10 := hm4094; let u11 := hm4097; let u12 := hm4117; let u13 := hm4128; let u14 := hm4135; let u15 := hm4146; let u16 := R.transF1 (R.symm 9 20 a0) u2; let u17 := R.transF1 (R.symm 9 20 a0) u8; let u18 := r4_1 hr3992 u3 u17 u5 u16 u0; let u19 := R.transF1 (R.symm 9 20 a0) u6; let u20 := R.transF1 (R.symm 5 14 u18) u15; let u21 := R.transF1 (R.symm 5 14 u18) u12; let u22 := R.symm 14 3 (r4_2 hr3993 u0 a2 (R.symmF u1) (R.symmF u19) (R.symmF u4)); let u23 := of_f (fun u_h => c4183 u21 u_h a1); let u24 := R.transF1 (R.symm 3 14 u22) u10; let u25 := R.transF1 (R.symm 4 12 u23) u13; hr4011 (R.symmF u7) (R.symmF u20) (R.symmF u24) (R.symmF u14) (R.symmF u25) (R.symmF u9)
  have c4259 : R.eq 9 20 = true → False := fun a0 => let u0 := hm3996; let u1 := hm4021; let u2 := hm4036; let u3 := hm4060; let u4 := hm4061; let u5 := hm4074; let u6 := hm4078; let u7 := R.transF1 (R.symm 9 20 a0) u1; let u8 := R.transF1 (R.symm 9 20 a0) u6; let u9 := r4_1 hr3992 u2 u8 u3 u7 u0; let u10 := R.transF2 u9 u4; let u11 := R.transF1 (R.symm 5 14 u9) u5; c4255 a0 u11 u10
  have c4260 : R.eq 5 14 = false → R.eq 5 20 = false → False := fun a0 a1 => let u0 := hm3996; let u1 := hm4006; let u2 := hm4036; let u3 := hm4060; let u4 := hm4072; let u5 := hm4089; let u6 := hm4107; let u7 := hm4147; let u8 := r4_4 hr3992 u2 a0 a1 u3 u0; let u9 := of_f (fun u_h => c4247 a0 a1 u_h); let u10 := R.transF2 (R.symm 8 20 u8) (R.symmF u1); let u11 := R.transF2 (R.symm 8 20 u8) (R.symmF u7); let u12 := R.transF1 (R.symm 14 18 u9) u4; c4190 u11 u10 u12
  have c4261 : R.eq 5 20 = false → False := fun a0 => let u0 := hm4078; let u1 := hm4104; let u2 := hm4124; let u3 := hm4125; let u4 := of_t (fun u_h => c4259 u_h); let u5 := R.symm 19 5 (r4_4 hr3995 (R.symmF u1) (R.symmF u4) (R.symmF a0) (R.symmF u3) (R.symmF u0)); let u6 := of_f (fun u_h => c4260 u_h a0); R.transC (R.symm 5 14 u6) u5 u2
  exact let u0 := hm3996; let u1 := hm4005; let u2 := hm4028; let u3 := hm4036; let u4 := hm4060; let u5 := hm4074; let u6 := hm4075; let u7 := hm4078; let u8 := hm4093; let u9 := hm4095; let u10 := hm4117; let u11 := hm4128; let u12 := hm4146; let u13 := hm4147; let u14 := hm4150; let u15 := of_t (fun u_h => c4259 u_h); let u16 := of_f (fun u_h => c4261 u_h); let u17 := R.transF2 (R.symm 5 20 u16) (R.symmF u0); let u18 := R.transF1 (R.symm 5 20 u16) u10; let u19 := R.transF1 (R.symm 5 20 u16) u5; let u20 := R.transF1 (R.symm 5 20 u16) (R.symmF u3); let u21 := of_f (fun u_h => c4196 u18 u_h u19); let u22 := of_f (fun u_h => c4181 u20 u_h u15); let u23 := of_f (fun u_h => c4235 u_h u20 u15); let u24 := R.transF1 (R.symm 4 17 u21) u11; let u25 := R.transF1 u22 u24; let u26 := R.transF1 u22 u1; let u27 := R.transF2 (R.symm 8 13 u23) (R.symmF u2); let u28 := R.symm 5 0 (r4_4 hr4073 (R.symmF u7) (R.symmF u26) (R.symmF u25) (R.symmF u12) (R.symmF u8)); let u29 := of_f (fun u_h => c4167 u_h u27 u17); R.transC u28 u29 u6

theorem bad24_116 : ¬ PathGood 2 4 (codeToTourney 7 1073437) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 1073437 c
  have hm3999 : R.eq 14 20 = false := hm2_of hnomono 4 5 6 rfl
  have hm4011 : R.eq 18 20 = false := R.symmF (hm2_of hnomono 5 6 3 rfl)
  have hm4046 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4079 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm4083 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4034 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4095 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4158 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4025 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4122 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm4188 : R.eq 17 20 = false := R.symmF (hm2_of hnomono 5 6 2 rfl)
  have hm4012 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm4024 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm4028 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4043 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4044 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm4064 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4078 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4098 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm4101 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4103 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4109 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4118 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4119 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4125 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4133 : R.eq 19 20 = false := R.symmF (hm2_of hnomono 5 6 4 rfl)
  have hm4141 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4142 : R.eq 4 13 = false := hm2_of hnomono 1 3 5 rfl
  have hm4156 : R.eq 14 19 = false := R.symmF (hm2_of hnomono 6 4 5 rfl)
  have hm4160 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4171 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4184 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4187 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4190 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4196 : R.eq 16 20 = false := R.symmF (hm2_of hnomono 5 6 1 rfl)
  have hm4137 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4185 : R.eq 13 20 = false := hm2_of hnomono 3 5 6 rfl
  have hm4009 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4100 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4121 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4163 : R.eq 3 13 = false := hm2_of hnomono 0 3 5 rfl
  have hr4091 : R.eq 8 14 = false → R.eq 8 20 = false → R.eq 8 18 = false → R.eq 14 20 = false → R.eq 14 18 = false → R.eq 20 18 = false → False := hr4_of hnorain 2 4 5 6 3 rfl
  have hr4191 : R.eq 14 20 = false → R.eq 14 18 = false → R.eq 14 5 = false → R.eq 20 18 = false → R.eq 20 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 4 5 6 3 2 rfl
  have hr4054 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 10 = false → R.eq 9 13 = false → R.eq 9 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 6 4 3 5 0 rfl
  have hr4067 : R.eq 20 17 = false → R.eq 20 8 = false → R.eq 20 9 = false → R.eq 17 8 = false → R.eq 17 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 5 6 2 4 3 rfl
  have hr3993 : R.eq 5 8 = false → R.eq 5 14 = false → R.eq 5 20 = false → R.eq 8 14 = false → R.eq 8 20 = false → R.eq 14 20 = false → False := hr4_of hnorain 3 2 4 5 6 rfl
  have hr4165 : R.eq 14 12 = false → R.eq 14 1 = false → R.eq 14 3 = false → R.eq 12 1 = false → R.eq 12 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 4 5 2 0 3 rfl
  have hr3997 : R.eq 20 19 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 5 6 4 3 2 rfl
  have hr3995 : R.eq 8 14 = false → R.eq 8 10 = false → R.eq 8 3 = false → R.eq 14 10 = false → R.eq 14 3 = false → R.eq 10 3 = false → False := hr4_of hnorain 2 4 5 0 3 rfl
  have hr4003 : R.eq 13 12 = false → R.eq 13 8 = false → R.eq 13 6 = false → R.eq 12 8 = false → R.eq 12 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 3 5 2 4 0 rfl
  have hr4179 : R.eq 13 10 = false → R.eq 13 0 = false → R.eq 13 2 = false → R.eq 10 0 = false → R.eq 10 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 3 5 0 1 2 rfl
  have hr4008 : R.eq 19 6 = false → R.eq 19 0 = false → R.eq 19 4 = false → R.eq 6 0 = false → R.eq 6 4 = false → R.eq 0 4 = false → False := hr4_of hnorain 6 4 0 1 3 rfl
  have hr4038 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 12 = false → R.eq 9 13 = false → R.eq 9 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 6 4 3 5 2 rfl
  have hr4114 : R.eq 16 4 = false → R.eq 16 13 = false → R.eq 16 12 = false → R.eq 4 13 = false → R.eq 4 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 6 1 3 5 2 rfl
  have hr4084 : R.eq 19 6 = false → R.eq 19 3 = false → R.eq 19 5 = false → R.eq 6 3 = false → R.eq 6 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 6 4 0 3 2 rfl
  have hr4085 : R.eq 18 13 = false → R.eq 18 12 = false → R.eq 18 8 = false → R.eq 13 12 = false → R.eq 13 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 6 3 5 2 4 rfl
  have hr4153 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 4 3 2 0 rfl
  have hr4173 : R.eq 8 9 = false → R.eq 8 13 = false → R.eq 8 20 = false → R.eq 9 13 = false → R.eq 9 20 = false → R.eq 13 20 = false → False := hr4_of hnorain 2 4 3 5 6 rfl
  have hr4006 : R.eq 4 5 = false → R.eq 4 8 = false → R.eq 4 14 = false → R.eq 5 8 = false → R.eq 5 14 = false → R.eq 8 14 = false → False := hr4_of hnorain 1 3 2 4 5 rfl
  have c4218 : R.eq 5 14 = false → R.eq 8 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4011; let u2 := hm4046; let u3 := hm4079; let u4 := hm4083; let u5 := r4_1 hr4091 u3 a1 u0 a2 (R.symmF u1); let u6 := R.transF1 (R.symm 8 20 u5) u2; hr4191 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF u6) (R.symmF u4)
  have c4222 : R.eq 9 10 = false → R.eq 10 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4095; let u2 := hm4158; hr4054 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4231 : R.eq 8 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4122; let u2 := hm4188; hr4067 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4238 : R.eq 5 20 = false → R.eq 8 18 = false → R.eq 8 20 = false → False := fun a0 _ a2 => let u0 := hm3999; let u1 := hm4012; let u2 := hm4024; let u3 := hm4025; let u4 := hm4028; let u5 := hm4034; let u6 := hm4043; let u7 := hm4044; let u8 := hm4046; let u9 := hm4064; let u10 := hm4078; let u11 := hm4079; let u12 := hm4095; let u13 := hm4098; let u14 := hm4101; let u15 := hm4103; let u16 := hm4109; let u17 := hm4118; let u18 := hm4119; let u19 := hm4125; let u20 := hm4133; let u21 := hm4141; let u22 := hm4142; let u23 := hm4156; let u24 := hm4158; let u25 := hm4160; let u26 := hm4171; let u27 := hm4184; let u28 := hm4187; let u29 := hm4190; let u30 := hm4196; let u31 := r4_1 hr3993 u8 a0 u11 a2 u0; let u32 := R.transF1 (R.symm 5 14 u31) u27; let u33 := R.transF1 (R.symm 5 14 u31) u19; let u34 := R.transF2 (R.symm 5 14 u31) u23; let u35 := R.symm 12 3 (r4_4 hr4165 (R.symmF u13) (R.symmF u32) (R.symmF u33) (R.symmF u26) u28); let u36 := R.symm 20 9 (r4_1 hr3997 (R.symmF u20) (R.symmF a0) (R.symmF u24) (R.symmF u34) (R.symmF u15)); let u37 := R.transF1 (R.symm 3 12 u35) (R.symmF u4); let u38 := R.transF1 (R.symm 3 12 u35) (R.symmF u16); let u39 := R.transF2 (R.symm 3 12 u35) (R.symmF u6); let u40 := R.transF2 (R.symm 9 20 u36) (R.symmF u30); let u41 := r4_1 hr3995 u11 (R.symmF u39) (R.symmF u1) (R.symmF u33) (R.symmF u16); let u42 := R.transF1 (R.symm 8 10 u41) u7; let u43 := R.transF2 (R.symm 8 10 u41) u5; let u44 := R.transF1 (R.symm 8 10 u41) (R.symmF u3); let u45 := R.symm 13 6 (r4_2 hr4003 (R.symmF u17) (R.symmF u43) (R.symmF u6) (R.symmF u37) (R.symmF u18)); let u46 := R.transF1 (R.symm 6 13 u45) u29; let u47 := R.transF2 u45 u21; let u48 := R.transF1 u45 u22; let u49 := R.symm 13 2 (r4_2 hr4179 (R.symmF u5) (R.symmF u46) (R.symmF u14) (R.symmF u42) u10); let u50 := of_f (fun u_h => c4222 u44 u_h u47); let u51 := R.transF2 u49 u9; let u52 := R.transF1 (R.symm 10 19 u50) u14; let u53 := R.transF1 (R.symm 10 19 u50) (R.symmF u38); let u54 := R.symm 19 4 (r4_2 hr4008 (R.symmF u21) (R.symmF u52) (R.symmF u29) (R.symmF u48) u25); let u55 := r4_4 hr4038 (R.symmF u24) (R.symmF u47) (R.symmF u53) u12 (R.symmF u17); let u56 := R.transF2 (R.symm 4 19 u54) (R.symmF u53); let u57 := R.transF2 u55 u40; hr4114 (R.symmF u2) (R.symmF u51) (R.symmF u57) u22 u56 (R.symmF u17)
  have c4243 : R.eq 3 19 = false → R.eq 5 6 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4125; let u2 := hm4141; hr4084 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4244 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4043; let u1 := hm4118; let u2 := hm4137; hr4085 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4261 : R.eq 4 12 = false → R.eq 12 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4118; let u2 := hm4142; hr4114 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u1)
  have c4290 : R.eq 1 9 = false → R.eq 1 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4103; let u1 := hm4158; let u2 := hm4184; hr4153 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4296 : R.eq 1 14 = false → R.eq 3 12 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4098; let u1 := hm4171; let u2 := hm4187; hr4165 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4302 : R.eq 8 13 = false → R.eq 8 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4095; let u2 := hm4185; hr4173 u0 a0 a1 u1 a2 u2
  have c4307 : R.eq 0 13 = false → R.eq 2 10 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4078; let u2 := hm4101; hr4179 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4327 : R.eq 9 20 = true → R.eq 13 14 = true → R.eq 18 19 = true → False := fun a0 a1 _ => let u0 := hm3999; let u1 := hm4012; let u2 := hm4025; let u3 := hm4028; let u4 := hm4043; let u5 := hm4044; let u6 := hm4046; let u7 := hm4064; let u8 := hm4079; let u9 := hm4095; let u10 := hm4101; let u11 := hm4103; let u12 := hm4109; let u13 := hm4118; let u14 := hm4119; let u15 := hm4125; let u16 := hm4141; let u17 := hm4142; let u18 := hm4158; let u19 := hm4160; let u20 := hm4171; let u21 := hm4184; let u22 := hm4187; let u23 := hm4190; let u24 := hm4196; let u25 := R.transF1 (R.symm 9 20 a0) u2; let u26 := R.transF1 (R.symm 9 20 a0) u11; let u27 := R.transF1 a1 u8; let u28 := r4_1 hr3993 u6 u26 u8 u25 u0; let u29 := R.transF1 (R.symm 5 14 u28) u21; let u30 := R.transF1 (R.symm 5 14 u28) u15; let u31 := of_f (fun u_h => c4296 u29 u_h u30); let u32 := R.transF1 (R.symm 3 12 u31) (R.symmF u3); let u33 := R.transF2 (R.symm 3 12 u31) (R.symmF u4); let u34 := R.symm 13 6 (r4_2 hr4003 (R.symmF u13) (R.symmF u27) (R.symmF u4) (R.symmF u32) (R.symmF u14)); let u35 := r4_1 hr3995 u8 (R.symmF u33) (R.symmF u1) (R.symmF u30) (R.symmF u12); let u36 := R.transF2 u34 u16; let u37 := R.transF1 (R.symm 8 10 u35) (R.symmF u2); let u38 := of_f (fun u_h => c4222 u37 u_h u36); let u39 := R.transF2 (R.symm 9 20 a0) (R.symmF u24); let u40 := R.transF1 (R.symm 3 12 u31) (R.symmF u12); let u41 := R.transF1 (R.symm 6 13 u34) u23; let u42 := R.transF1 u34 u17; let u43 := R.transF1 (R.symm 8 10 u35) u5; let u44 := R.transF1 (R.symm 10 19 u38) u10; let u45 := R.symm 19 4 (r4_2 hr4008 (R.symmF u16) (R.symmF u44) (R.symmF u23) (R.symmF u42) u19); let u46 := R.transF1 (R.symm 10 19 u38) (R.symmF u40); let u47 := of_f (fun u_h => c4307 u41 u43 u_h); let u48 := R.transF2 (R.symm 4 19 u45) (R.symmF u46); let u49 := r4_4 hr4038 (R.symmF u18) (R.symmF u36) (R.symmF u46) u9 (R.symmF u13); let u50 := R.transF2 u47 u7; let u51 := of_f (fun u_h => c4261 u48 u_h u50); R.transC u49 u51 u39
  have c4328 : R.eq 13 14 = true → R.eq 18 19 = true → False := fun a0 a1 => let u0 := hm4046; let u1 := hm4079; let u2 := hm4083; let u3 := hm4103; let u4 := hm4133; let u5 := hm4158; let u6 := hm4185; let u7 := R.transF1 (R.symm 18 19 a1) u2; let u8 := R.transF1 a0 u1; let u9 := of_t (fun u_h => c4327 u_h a0 a1); let u10 := R.symm 20 5 (r4_2 hr3997 (R.symmF u4) (R.symmF u9) (R.symmF u5) (R.symmF u7) (R.symmF u3)); let u11 := of_f (fun u_h => c4302 u8 u_h u9); R.transC u10 (R.symm 8 20 u11) u0
  have c4329 : R.eq 9 20 = false → R.eq 18 19 = true → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4046; let u2 := hm4079; let u3 := hm4083; let u4 := hm4103; let u5 := hm4133; let u6 := hm4137; let u7 := hm4156; let u8 := hm4158; let u9 := hm4185; let u10 := R.transF1 a1 u7; let u11 := R.transF1 (R.symm 18 19 a1) u3; let u12 := R.symm 20 5 (r4_2 hr3997 (R.symmF u5) (R.symmF a0) (R.symmF u8) (R.symmF u11) (R.symmF u4)); let u13 := R.transF2 (R.symm 5 20 u12) (R.symmF u0); let u14 := R.transF1 (R.symm 5 20 u12) (R.symmF u1); let u15 := of_f (fun u_h => c4218 u13 u_h u10); let u16 := of_f (fun u_h => c4302 u_h u14 a0); R.transC (R.symm 8 13 u16) u15 u6
  have c4330 : R.eq 18 19 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4012; let u2 := hm4025; let u3 := hm4028; let u4 := hm4043; let u5 := hm4046; let u6 := hm4079; let u7 := hm4083; let u8 := hm4095; let u9 := hm4103; let u10 := hm4109; let u11 := hm4118; let u12 := hm4119; let u13 := hm4125; let u14 := hm4137; let u15 := hm4141; let u16 := hm4156; let u17 := hm4158; let u18 := hm4171; let u19 := hm4184; let u20 := hm4187; let u21 := of_f (fun u_h => c4329 u_h a0); let u22 := R.transF1 (R.symm 9 20 u21) u2; let u23 := R.transF1 (R.symm 9 20 u21) u9; let u24 := r4_1 hr3993 u5 u23 u6 u22 u0; let u25 := of_f (fun u_h => c4238 u23 u_h u22); let u26 := R.transF1 (R.symm 5 14 u24) u19; let u27 := R.transF1 (R.symm 5 14 u24) u13; let u28 := R.transF2 (R.symm 5 14 u24) u16; let u29 := R.transF2 (R.symm 8 18 u25) (R.symmF u14); let u30 := of_f (fun u_h => c4296 u26 u_h u27); let u31 := R.transF1 (R.symm 3 12 u30) (R.symmF u3); let u32 := R.transF2 (R.symm 3 12 u30) (R.symmF u4); let u33 := R.symm 13 6 (r4_2 hr4003 (R.symmF u11) (R.symmF u29) (R.symmF u4) (R.symmF u31) (R.symmF u12)); let u34 := r4_1 hr3995 u6 (R.symmF u32) (R.symmF u1) (R.symmF u27) (R.symmF u10); let u35 := R.transF2 u33 u15; let u36 := R.transF1 (R.symm 8 10 u34) (R.symmF u2); let u37 := of_f (fun u_h => c4222 u36 u_h u35); let u38 := of_t (fun u_h => c4328 u_h a0); let u39 := R.transF1 (R.symm 10 19 u37) u10; let u40 := R.transF2 (R.symm 5 14 u24) (R.symmF u38); let u41 := of_f (fun u_h => c4243 u39 u_h u28); R.transC u41 u33 u40
  have c4331 : R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4012; let u2 := hm4025; let u3 := hm4028; let u4 := hm4043; let u5 := hm4046; let u6 := hm4079; let u7 := hm4083; let u8 := hm4095; let u9 := hm4109; let u10 := hm4118; let u11 := hm4119; let u12 := hm4125; let u13 := hm4137; let u14 := hm4141; let u15 := hm4158; let u16 := hm4171; let u17 := hm4184; let u18 := hm4187; let u19 := of_t (fun u_h => c4330 u_h); let u20 := r4_1 hr3993 u5 a0 u6 a1 u0; let u21 := of_f (fun u_h => c4238 a0 u_h a1); let u22 := R.transF1 (R.symm 5 14 u20) u17; let u23 := R.transF1 (R.symm 5 14 u20) u12; let u24 := R.transF2 (R.symm 8 18 u21) u19; let u25 := R.transF2 (R.symm 8 18 u21) (R.symmF u13); let u26 := of_f (fun u_h => c4296 u22 u_h u23); let u27 := R.transF1 (R.symm 3 12 u26) (R.symmF u3); let u28 := R.transF2 (R.symm 3 12 u26) (R.symmF u4); let u29 := r4_1 hr3995 u6 (R.symmF u28) (R.symmF u1) (R.symmF u23) (R.symmF u9); let u30 := R.symm 13 6 (r4_2 hr4003 (R.symmF u10) (R.symmF u25) (R.symmF u4) (R.symmF u27) (R.symmF u11)); let u31 := R.transF2 u29 u24; let u32 := R.transF1 (R.symm 8 10 u29) (R.symmF u2); let u33 := R.transF2 u30 u14; c4222 u32 u31 u33
  have c4332 : R.eq 9 20 = true → False := fun a0 => let u0 := hm4025; let u1 := hm4103; let u2 := R.transF1 (R.symm 9 20 a0) u0; let u3 := of_f (fun u_h => c4331 u_h u2); R.transC u3 (R.symm 9 20 a0) u1
  have c4333 : R.eq 8 20 = false → False := fun a0 => let u0 := hm3999; let u1 := hm4009; let u2 := hm4012; let u3 := hm4028; let u4 := hm4034; let u5 := hm4046; let u6 := hm4079; let u7 := hm4100; let u8 := hm4109; let u9 := hm4121; let u10 := hm4122; let u11 := hm4133; let u12 := hm4141; let u13 := hm4142; let u14 := hm4156; let u15 := hm4158; let u16 := hm4160; let u17 := hm4163; let u18 := hm4184; let u19 := hm4185; let u20 := hm4188; let u21 := hm4190; let u22 := of_t (fun u_h => c4332 u_h); let u23 := of_f (fun u_h => c4231 a0 u_h u22); let u24 := of_f (fun u_h => c4302 u_h a0 u22); let u25 := of_f (fun u_h => c4331 u_h a0); let u26 := R.transF1 u23 u1; let u27 := R.transF1 u24 u17; let u28 := R.transF2 (R.symm 8 13 u24) (R.symmF u4); let u29 := R.transF1 u24 u13; let u30 := R.transF2 (R.symm 5 20 u25) (R.symmF u11); let u31 := R.transF2 (R.symm 5 20 u25) (R.symmF u0); let u32 := of_f (fun u_h => c4290 u26 u_h u30); let u33 := R.symm 14 3 (r4_4 hr3995 u6 u28 (R.symmF u27) (R.symmF u2) (R.symmF u8)); let u34 := r4_2 hr4006 u7 u29 u5 u31 u6; let u35 := R.transF1 (R.symm 1 19 u32) u9; let u36 := R.transF1 (R.symm 3 14 u33) (R.symmF u3); let u37 := R.transF2 (R.symm 4 14 u34) (R.symmF u36); let u38 := R.transF2 (R.symm 4 14 u34) u14; hr4008 (R.symmF u12) (R.symmF u35) (R.symmF u38) (R.symmF u21) (R.symmF u37) u16
  exact let u0 := hm4011; let u1 := hm4046; let u2 := hm4079; let u3 := hm4083; let u4 := hm4098; let u5 := hm4103; let u6 := hm4118; let u7 := hm4133; let u8 := hm4137; let u9 := hm4156; let u10 := hm4158; let u11 := hm4185; let u12 := of_t (fun u_h => c4332 u_h); let u13 := of_f (fun u_h => c4333 u_h); let u14 := R.transF2 (R.symm 8 20 u13) (R.symmF u0); let u15 := R.transF2 (R.symm 8 20 u13) (R.symmF u11); let u16 := R.transF1 (R.symm 8 20 u13) u1; let u17 := of_f (fun u_h => c4244 u15 u14 u_h); let u18 := R.symm 19 5 (r4_4 hr3997 (R.symmF u7) (R.symmF u12) (R.symmF u16) (R.symmF u10) (R.symmF u5)); let u19 := R.transF1 (R.symm 12 18 u17) (R.symmF u4); let u20 := R.transF2 (R.symm 5 19 u18) (R.symmF u9); c4218 u20 u14 u19

theorem bad24_117 : ¬ PathGood 2 4 (codeToTourney 8 2) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 2 c
  have hm9851 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm9939 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9958 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm9855 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9863 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9883 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9866 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm9887 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9882 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9910 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9897 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9924 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9953 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9847 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9950 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9952 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9884 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9865 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9916 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9833 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9949 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9926 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9942 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9839 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9843 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9858 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9850 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9902 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm9955 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9925 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9933 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hr9888 : R.eq 9 3 = false → R.eq 9 1 = false → R.eq 9 2 = false → R.eq 3 1 = false → R.eq 3 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 4 3 0 2 1 rfl
  have hr9895 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr9896 : R.eq 19 6 = false → R.eq 19 1 = false → R.eq 19 2 = false → R.eq 6 1 = false → R.eq 6 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 6 4 0 2 1 rfl
  have hr9911 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 4 = false → R.eq 19 9 = false → R.eq 19 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 7 6 4 3 1 rfl
  have hr9912 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 6 5 3 1 rfl
  have hr9915 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr9919 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 7 6 5 3 0 rfl
  have hr9920 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9927 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9928 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 4 2 1 0 rfl
  have hr9943 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 1 = false → R.eq 19 6 = false → R.eq 19 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 7 6 4 0 2 rfl
  have hr9961 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 4 2 1 0 rfl
  have hr9834 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have hr9886 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 6 5 4 2 rfl
  have hr9840 : R.eq 14 6 = false → R.eq 14 1 = false → R.eq 14 2 = false → R.eq 6 1 = false → R.eq 6 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 5 4 0 2 1 rfl
  have hr9893 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 1 = false → R.eq 18 3 = false → R.eq 18 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 7 6 3 0 2 rfl
  have hr9837 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have hr9836 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 4 3 1 0 rfl
  have c9977 : R.eq 1 9 = false → R.eq 2 3 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9939; let u2 := hm9958; hr9888 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c9980 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9863; let u2 := hm9883; hr9895 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c9981 : R.eq 1 19 = false → R.eq 2 6 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9866; let u2 := hm9887; hr9896 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c9989 : R.eq 4 19 = false → R.eq 4 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9882; let u1 := hm9883; let u2 := hm9910; hr9911 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c9990 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9897; let u1 := hm9924; let u2 := hm9953; hr9912 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c9991 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9950; let u2 := hm9952; hr9915 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c9994 : R.eq 3 20 = false → R.eq 3 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9884; let u1 := hm9897; let u2 := hm9953; hr9919 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c9995 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9883; let u2 := hm9916; hr9920 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c9998 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9897; let u2 := hm9949; hr9927 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c9999 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9863; let u2 := hm9926; hr9928 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10009 : R.eq 1 19 = false → R.eq 1 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9866; let u1 := hm9883; let u2 := hm9887; hr9943 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10014 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9926; let u2 := hm9942; hr9961 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10020 : R.eq 4 27 = false → R.eq 0 9 = false → R.eq 0 27 = false → R.eq 2 27 = false → R.eq 4 19 = false → False := fun a0 _ a2 a3 a4 => let u0 := hm9839; let u1 := hm9843; let u2 := hm9858; let u3 := hm9926; let u4 := hm9950; let u5 := hm9952; let u6 := of_f (fun u_h => c9989 a4 a0 u_h); let u7 := R.symm 18 0 (r4_4 hr9834 (R.symmF u4) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF u1)); let u8 := R.transF1 (R.symm 9 27 u6) u2; let u9 := R.transF1 (R.symm 0 18 u7) (R.symmF u3); c9991 u9 a3 u8
  have c10021 : R.eq 14 27 = false → R.eq 1 27 = true → R.eq 2 14 = false → R.eq 2 27 = false → R.eq 8 20 = false → False := fun a0 a1 a2 a3 a4 => let u0 := hm9833; let u1 := hm9843; let u2 := hm9850; let u3 := hm9851; let u4 := hm9866; let u5 := hm9882; let u6 := hm9887; let u7 := hm9897; let u8 := hm9902; let u9 := hm9924; let u10 := hm9939; let u11 := hm9942; let u12 := hm9949; let u13 := hm9953; let u14 := hm9958; let u15 := R.transF1 (R.symm 1 27 a1) u8; let u16 := R.transF1 (R.symm 1 27 a1) (R.symmF u14); let u17 := R.transF2 (R.symm 1 27 a1) (R.symmF a0); let u18 := R.symm 27 8 (r4_2 hr9886 (R.symmF u7) (R.symmF a0) (R.symmF u12) (R.symmF a4) (R.symmF u11)); let u19 := R.symm 6 2 (r4_4 hr9840 (R.symmF u2) (R.symmF u17) (R.symmF a2) (R.symmF u4) u3); let u20 := R.transF1 u18 u15; let u21 := R.transF2 (R.symm 2 6 u19) u6; let u22 := of_f (fun u_h => c10014 u20 u_h a2); let u23 := of_f (fun u_h => c9999 u20 u_h u21); let u24 := R.transF1 (R.symm 0 19 u23) (R.symmF u1); let u25 := R.transF2 (R.symm 0 14 u22) (R.symmF u0); let u26 := of_f (fun u_h => c10020 u_h u25 u15 a3 u24); let u27 := R.transF1 (R.symm 4 27 u26) (R.symmF u9); let u28 := R.transF1 (R.symm 4 27 u26) (R.symmF u5); let u29 := of_f (fun u_h => c9994 u_h u16 u27); let u30 := of_f (fun u_h => c9998 u_h u28 a0); R.transC u29 (R.symm 9 20 u30) u10
  have c10022 : R.eq 1 27 = true → R.eq 2 14 = false → R.eq 2 27 = false → R.eq 8 20 = false → False := fun a0 a1 a2 a3 => let u0 := hm9902; let u1 := hm9926; let u2 := hm9942; let u3 := hm9955; let u4 := R.transF1 (R.symm 1 27 a0) u0; let u5 := of_f (fun u_h => c10021 u_h a0 a1 a2 a3); let u6 := R.transF1 (R.symm 14 27 u5) u3; let u7 := R.transF1 (R.symm 14 27 u5) u2; let u8 := of_f (fun u_h => c9995 u_h u4 u6); let u9 := of_f (fun u_h => c9980 u_h a2 u7); R.transC u8 (R.symm 2 19 u9) u1
  have c10024 : R.eq 9 27 = true → R.eq 1 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9858; let u2 := hm9925; let u3 := hm9939; let u4 := hm9950; let u5 := hm9952; let u6 := hm9958; let u7 := R.transF1 (R.symm 9 27 a0) u3; let u8 := R.transF1 (R.symm 9 27 a0) u1; let u9 := R.symm 18 1 (r4_4 hr9893 (R.symmF u4) (R.symmF u7) (R.symmF a1) (R.symmF u2) (R.symmF u6)); let u10 := of_f (fun u_h => c9991 u_h a2 u8); R.transC u9 (R.symm 2 18 u10) u0
  have c10027 : R.eq 14 27 = true → R.eq 2 27 = true → False := fun a0 a1 => let u0 := hm9850; let u1 := hm9851; let u2 := hm9902; let u3 := hm9926; let u4 := hm9955; let u5 := R.transF1 (R.symm 14 27 a0) u0; let u6 := R.transF1 (R.symm 14 27 a0) u4; let u7 := R.transF1 (R.symm 2 27 a1) u3; let u8 := R.transF1 (R.symm 2 27 a1) u1; let u9 := of_f (fun u_h => c10009 u_h u8 u5); let u10 := of_f (fun u_h => c9995 u_h u7 u6); R.transC u10 (R.symm 1 19 u9) u2
  have c10028 : R.eq 4 27 = false → R.eq 2 27 = true → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm9839; let u1 := hm9843; let u2 := hm9851; let u3 := hm9902; let u4 := hm9925; let u5 := hm9926; let u6 := hm9939; let u7 := hm9950; let u8 := hm9958; let u9 := of_f (fun u_h => c9989 a2 a0 u_h); let u10 := R.transF1 (R.symm 2 27 a1) u5; let u11 := R.transF1 (R.symm 2 27 a1) u2; let u12 := R.transF1 (R.symm 9 27 u9) u6; let u13 := R.symm 18 0 (r4_4 hr9834 (R.symmF u7) (R.symmF a0) (R.symmF u10) (R.symmF u0) (R.symmF u1)); let u14 := R.symm 18 1 (r4_4 hr9893 (R.symmF u7) (R.symmF u12) (R.symmF u11) (R.symmF u4) (R.symmF u8)); R.transC u13 (R.symm 1 18 u14) u3
  have c10029 : R.eq 4 27 = true → R.eq 2 27 = true → False := fun a0 a1 => let u0 := hm9858; let u1 := hm9882; let u2 := hm9897; let u3 := hm9924; let u4 := hm9933; let u5 := hm9949; let u6 := hm9952; let u7 := hm9953; let u8 := R.transF1 (R.symm 4 27 a0) (R.symmF u3); let u9 := R.transF1 (R.symm 4 27 a0) (R.symmF u1); let u10 := of_t (fun u_h => c10027 u_h a1); let u11 := of_f (fun u_h => c9998 u_h u9 u10); let u12 := R.transF1 (R.symm 2 27 a1) (R.symmF u6); let u13 := R.symm 20 5 (r4_4 hr9837 (R.symmF u2) (R.symmF u8) (R.symmF u12) (R.symmF u7) (R.symmF u4)); R.transC u13 (R.symm 9 20 u11) u0
  have c10030 : R.eq 2 27 = true → False := fun a0 => let u0 := hm9839; let u1 := hm9843; let u2 := hm9851; let u3 := hm9882; let u4 := hm9884; let u5 := hm9902; let u6 := hm9924; let u7 := hm9925; let u8 := hm9926; let u9 := hm9939; let u10 := hm9949; let u11 := hm9950; let u12 := hm9953; let u13 := hm9955; let u14 := hm9958; let u15 := R.transF1 (R.symm 2 27 a0) u8; let u16 := R.transF1 (R.symm 2 27 a0) u2; let u17 := of_t (fun u_h => c10029 u_h a0); let u18 := R.symm 18 0 (r4_4 hr9834 (R.symmF u11) (R.symmF u17) (R.symmF u15) (R.symmF u0) (R.symmF u1)); let u19 := of_f (fun u_h => c10028 u17 a0 u_h); let u20 := R.transF1 (R.symm 4 19 u19) u1; let u21 := of_f (fun u_h => c9995 u20 u15 u_h); let u22 := R.transF1 (R.symm 7 27 u21) (R.symmF u13); let u23 := R.transF1 (R.symm 0 18 u18) (R.symmF u5); let u24 := R.symm 27 3 (r4_1 hr9893 (R.symmF u11) (R.symmF u16) (R.symmF u7) (R.symmF u23) (R.symmF u14)); let u25 := R.transF1 (R.symm 3 27 u24) (R.symmF u4); let u26 := of_f (fun u_h => c9990 u_h u17 u25); let u27 := R.transF1 (R.symm 4 20 u26) (R.symmF u3); let u28 := of_f (fun u_h => c9998 u27 u_h u22); R.transC u24 (R.symm 9 27 u28) u9
  have c10037 : R.eq 2 18 = true → R.eq 4 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9839; let u1 := hm9843; let u2 := hm9851; let u3 := hm9882; let u4 := hm9884; let u5 := hm9902; let u6 := hm9924; let u7 := hm9925; let u8 := hm9926; let u9 := hm9942; let u10 := hm9949; let u11 := hm9950; let u12 := hm9953; let u13 := hm9958; let u14 := of_t (fun u_h => c10030 u_h); let u15 := R.transF1 (R.symm 2 18 a0) u8; let u16 := of_f (fun u_h => c9989 u_h a1 a2); let u17 := R.symm 27 0 (r4_2 hr9834 (R.symmF u11) (R.symmF a1) (R.symmF u0) (R.symmF u15) (R.symmF u1)); let u18 := R.transF1 (R.symm 0 27 u17) (R.symmF u5); let u19 := R.transF1 (R.symm 2 18 a0) u2; let u20 := R.transF2 (R.symm 2 18 a0) (R.symmF u0); let u21 := R.symm 27 3 (r4_1 hr9893 (R.symmF u11) (R.symmF u18) (R.symmF u7) (R.symmF u19) (R.symmF u13)); let u22 := R.transF1 (R.symm 4 19 u16) u20; let u23 := of_f (fun u_h => c9980 u22 u14 u_h); let u24 := R.transF1 (R.symm 8 27 u23) (R.symmF u9); let u25 := of_f (fun u_h => c9998 u_h a2 u24); let u26 := R.transF1 (R.symm 9 20 u25) u3; let u27 := of_f (fun u_h => c9990 u26 a1 u_h); R.transC u21 (R.symm 13 27 u27) u4
  have c10038 : R.eq 9 27 = false → R.eq 4 27 = false → False := fun a0 a1 => let u0 := hm9843; let u1 := hm9850; let u2 := hm9851; let u3 := hm9882; let u4 := hm9902; let u5 := hm9924; let u6 := hm9933; let u7 := hm9942; let u8 := hm9949; let u9 := hm9950; let u10 := hm9952; let u11 := hm9953; let u12 := hm9955; let u13 := of_t (fun u_h => c10030 u_h); let u14 := of_t (fun u_h => c10037 u_h a1 a0); let u15 := of_f (fun u_h => c9991 u14 u13 u_h); let u16 := of_f (fun u_h => c9989 u_h a1 a0); let u17 := R.transF1 (R.symm 5 27 u15) (R.symmF u6); let u18 := R.transF1 (R.symm 4 19 u16) u0; let u19 := of_f (fun u_h => c9990 u_h a1 u17); let u20 := R.transF1 (R.symm 4 20 u19) (R.symmF u3); let u21 := of_f (fun u_h => c9998 u20 a0 u_h); let u22 := R.transF1 (R.symm 14 27 u21) u12; let u23 := of_f (fun u_h => c9995 u18 u_h u22); let u24 := R.transF1 (R.symm 0 27 u23) (R.symmF u4); let u25 := R.transF1 (R.symm 14 27 u21) u1; let u26 := of_f (fun u_h => c10009 u_h u24 u25); let u27 := R.transF1 (R.symm 14 27 u21) u7; let u28 := of_f (fun u_h => c9980 u_h u13 u27); R.transC u26 (R.symm 2 19 u28) u2
  have c10039 : R.eq 4 27 = false → False := fun a0 => let u0 := hm9839; let u1 := hm9843; let u2 := hm9858; let u3 := hm9902; let u4 := hm9926; let u5 := hm9950; let u6 := hm9952; let u7 := of_t (fun u_h => c10030 u_h); let u8 := of_f (fun u_h => c10038 u_h a0); let u9 := of_f (fun u_h => c10024 u8 u_h u7); let u10 := R.transF1 (R.symm 9 27 u8) u2; let u11 := R.transF1 (R.symm 1 27 u9) u3; let u12 := of_f (fun u_h => c9991 u_h u7 u10); let u13 := R.symm 18 0 (r4_4 hr9834 (R.symmF u5) (R.symmF a0) (R.symmF u11) (R.symmF u0) (R.symmF u1)); R.transC u13 (R.symm 2 18 u12) u4
  have c10072 : R.eq 0 19 = false → False := fun a0 => let u0 := hm9843; let u1 := hm9882; let u2 := hm9883; let u3 := hm9902; let u4 := hm9910; let u5 := hm9924; let u6 := hm9926; let u7 := hm9939; let u8 := hm9949; let u9 := hm9953; let u10 := hm9955; let u11 := hm9958; let u12 := of_t (fun u_h => c10030 u_h); let u13 := of_f (fun u_h => c10039 u_h); let u14 := R.transF1 (R.symm 4 27 u13) u0; let u15 := R.transF2 (R.symm 4 27 u13) (R.symmF u2); let u16 := R.transF1 (R.symm 4 27 u13) (R.symmF u5); let u17 := R.transF1 (R.symm 4 27 u13) (R.symmF u1); let u18 := of_f (fun u_h => c9995 a0 u14 u_h); let u19 := R.symm 9 0 (r4_4 hr9836 (R.symmF u4) (R.symmF u15) (R.symmF a0) (R.symmF u1) (R.symmF u0)); let u20 := R.transF1 (R.symm 7 27 u18) (R.symmF u10); let u21 := R.transF1 (R.symm 0 9 u19) (R.symmF u3); let u22 := R.transF1 (R.symm 0 9 u19) (R.symmF u6); let u23 := of_f (fun u_h => c9998 u_h u17 u20); let u24 := of_f (fun u_h => c9977 u21 u_h u22); let u25 := R.transF1 (R.symm 9 20 u23) u7; let u26 := R.transF2 u24 u12; c9994 u25 u26 u16
  exact let u0 := hm9850; let u1 := hm9897; let u2 := hm9902; let u3 := hm9926; let u4 := of_t (fun u_h => c10030 u_h); let u5 := of_f (fun u_h => c10072 u_h); let u6 := R.transF1 (R.symm 0 19 u5) (R.symmF u2); let u7 := R.transF1 (R.symm 0 19 u5) (R.symmF u3); let u8 := of_f (fun u_h => c9981 u6 u_h u7); let u9 := of_f (fun u_h => c9980 u7 u4 u_h); let u10 := R.transF2 u8 u4; let u11 := R.transF2 (R.symm 2 6 u8) u0; let u12 := R.transF2 (R.symm 8 27 u9) (R.symmF u1); let u13 := of_f (fun u_h => c10009 u6 u_h u10); c10022 u13 u11 u4 u12

theorem bad24_118 : ¬ PathGood 2 4 (codeToTourney 8 17) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 17 c
  have hm9853 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9903 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm9962 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9857 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9884 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9921 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9852 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9858 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9914 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm9830 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9967 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9843 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9887 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9908 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9975 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9868 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9886 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm9894 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9966 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm9959 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9837 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm9842 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9861 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm9875 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9905 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9915 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm9916 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9936 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9961 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9970 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9974 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9865 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9950 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9901 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm9942 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9844 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9977 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr9860 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 4 = false → R.eq 17 2 = false → R.eq 17 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 7 6 2 1 3 rfl
  have hr9883 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 7 6 4 3 2 rfl
  have hr9895 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr9917 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr9919 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 7 6 2 0 1 rfl
  have hr9930 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 7 6 5 3 0 rfl
  have hr9939 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9955 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 4 = false → R.eq 19 7 = false → R.eq 19 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 7 6 4 1 3 rfl
  have hr9972 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 7 6 4 0 1 rfl
  have hr9982 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 4 2 0 1 rfl
  have hr9873 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 4 = false → R.eq 12 2 = false → R.eq 12 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 5 2 1 3 rfl
  have hr9832 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr9848 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 7 6 3 0 1 rfl
  have hr9864 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 4 = false → R.eq 8 2 = false → R.eq 8 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 5 4 2 1 3 rfl
  have hr9841 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 3 = false → R.eq 19 9 = false → R.eq 19 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 7 6 4 3 0 rfl
  have hr9829 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 4 = false → R.eq 8 2 = false → R.eq 8 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 4 2 1 3 rfl
  have hr9833 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have c9988 : R.eq 2 27 = false → R.eq 4 17 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9903; let u2 := hm9962; hr9860 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10000 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9884; let u2 := hm9921; hr9883 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10004 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9858; let u2 := hm9914; hr9895 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10012 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9857; let u2 := hm9967; hr9917 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10014 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9914; let u2 := hm9962; hr9919 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10022 : R.eq 3 20 = false → R.eq 3 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9887; let u1 := hm9908; let u2 := hm9975; hr9930 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10027 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9908; let u2 := hm9967; hr9939 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10039 : R.eq 4 19 = false → R.eq 4 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm9884; let u2 := hm9886; hr9955 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10049 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9884; let u1 := hm9894; let u2 := hm9966; hr9972 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10054 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9914; let u2 := hm9959; hr9982 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10060 : R.eq 5 20 = true → R.eq 3 27 = false → False := fun a0 a1 => let u0 := hm9837; let u1 := hm9842; let u2 := hm9861; let u3 := hm9875; let u4 := hm9903; let u5 := hm9905; let u6 := hm9908; let u7 := hm9914; let u8 := hm9915; let u9 := hm9916; let u10 := hm9936; let u11 := hm9961; let u12 := hm9970; let u13 := hm9974; let u14 := R.transF1 (R.symm 5 20 a0) u11; let u15 := R.transF1 (R.symm 5 20 a0) (R.symmF u1); let u16 := R.transF1 (R.symm 5 20 a0) u13; let u17 := R.transF1 (R.symm 5 20 a0) u2; let u18 := R.symm 12 4 (r4_4 hr9873 (R.symmF u3) (R.symmF u16) (R.symmF u17) (R.symmF u9) u4); let u19 := R.transF1 (R.symm 4 12 u18) u0; let u20 := R.symm 20 0 (r4_2 hr9832 (R.symmF u3) (R.symmF u14) (R.symmF u5) (R.symmF u19) (R.symmF u7)); let u21 := R.transF2 (R.symm 0 20 u20) u6; let u22 := R.symm 18 0 (r4_4 hr9848 (R.symmF u12) (R.symmF a1) (R.symmF u21) (R.symmF u10) (R.symmF u8)); R.transC (R.symm 0 18 u22) u20 u15
  have c10061 : R.eq 9 27 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9837; let u1 := hm9842; let u2 := hm9861; let u3 := hm9865; let u4 := hm9903; let u5 := hm9908; let u6 := hm9915; let u7 := hm9936; let u8 := hm9950; let u9 := hm9959; let u10 := hm9961; let u11 := hm9967; let u12 := hm9970; let u13 := hm9974; let u14 := R.transF2 (R.symm 9 27 a0) (R.symmF u5); let u15 := R.transF1 (R.symm 9 27 a0) u8; let u16 := of_t (fun u_h => c10060 u_h u15); let u17 := of_f (fun u_h => c10012 u_h u16 u14); let u18 := R.transF1 (R.symm 5 14 u17) u10; let u19 := R.transF1 (R.symm 5 14 u17) u13; let u20 := R.transF1 (R.symm 5 14 u17) u2; let u21 := R.transF2 u17 u1; let u22 := R.symm 8 4 (r4_4 hr9864 (R.symmF u9) (R.symmF u19) (R.symmF u20) (R.symmF u3) u4); let u23 := R.transF1 (R.symm 4 8 u22) u0; let u24 := of_f (fun u_h => c10054 u23 u_h u18); let u25 := R.transF2 (R.symm 0 14 u24) a1; let u26 := R.transF2 (R.symm 0 14 u24) u21; hr9848 (R.symmF u12) (R.symmF u15) (R.symmF u25) (R.symmF u7) (R.symmF u26) (R.symmF u6)
  have c10062 : R.eq 3 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9837; let u1 := hm9852; let u2 := hm9865; let u3 := hm9884; let u4 := hm9901; let u5 := hm9903; let u6 := hm9914; let u7 := hm9915; let u8 := hm9921; let u9 := hm9942; let u10 := hm9950; let u11 := hm9961; let u12 := hm9967; let u13 := hm9974; let u14 := hm9975; let u15 := of_t (fun u_h => c10061 u_h a1); let u16 := of_f (fun u_h => c10027 u_h u15 a1); let u17 := R.symm 19 3 (r4_4 hr9841 (R.symmF u3) (R.symmF u15) (R.symmF a0) (R.symmF u8) (R.symmF u10)); let u18 := R.transF1 (R.symm 3 19 u17) u7; let u19 := R.transF1 (R.symm 3 19 u17) (R.symmF u4); let u20 := R.transF1 (R.symm 9 20 u16) u10; let u21 := of_f (fun u_h => c10022 u20 a0 u_h); let u22 := R.transF1 (R.symm 13 27 u21) u9; let u23 := of_f (fun u_h => c10000 u_h u22 u15); let u24 := R.transF1 (R.symm 5 19 u23) u11; let u25 := R.transF1 (R.symm 5 19 u23) u13; let u26 := of_f (fun u_h => c10004 u_h u18 u24); let u27 := R.symm 8 4 (r4_4 hr9829 (R.symmF u1) (R.symmF u25) (R.symmF u19) (R.symmF u2) u5); R.transC u26 (R.symm 4 8 u27) u0
  have c10063 : R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9837; let u1 := hm9857; let u2 := hm9887; let u3 := hm9901; let u4 := hm9903; let u5 := hm9908; let u6 := hm9915; let u7 := hm9942; let u8 := hm9961; let u9 := hm9962; let u10 := hm9967; let u11 := hm9974; let u12 := hm9975; let u13 := of_f (fun u_h => c10027 u_h a0 a1); let u14 := of_f (fun u_h => c10062 u_h a1); let u15 := R.transF1 (R.symm 9 20 u13) u1; let u16 := R.transF1 (R.symm 3 27 u14) u6; let u17 := R.transF1 (R.symm 3 27 u14) (R.symmF u3); let u18 := R.transF1 (R.symm 3 27 u14) (R.symmF u2); let u19 := R.symm 27 5 (r4_2 hr9833 (R.symmF u5) (R.symmF u18) (R.symmF u12) (R.symmF u15) (R.symmF u7)); let u20 := R.transF1 (R.symm 5 27 u19) u8; let u21 := R.transF1 (R.symm 5 27 u19) u11; let u22 := of_f (fun u_h => c10014 u_h u16 u20); let u23 := of_f (fun u_h => c9988 u21 u_h u17); R.transC u22 (R.symm 4 17 u23) u0
  have c10064 : R.eq 14 27 = false → False := fun a0 => let u0 := of_t (fun u_h => c10061 u_h a0); c10063 u0 a0
  have c10074 : R.eq 3 27 = true → False := fun a0 => let u0 := hm9837; let u1 := hm9844; let u2 := hm9901; let u3 := hm9915; let u4 := hm9977; let u5 := of_f (fun u_h => c10064 u_h); let u6 := R.transF1 (R.symm 14 27 u5) u1; let u7 := R.transF1 (R.symm 14 27 u5) u4; let u8 := R.transF1 (R.symm 3 27 a0) u3; let u9 := of_f (fun u_h => c10049 u_h u8 u6); let u10 := R.transF1 (R.symm 3 27 a0) (R.symmF u2); let u11 := of_f (fun u_h => c10039 u_h u10 u7); R.transC u9 (R.symm 4 19 u11) u0
  exact let u0 := hm9830; let u1 := hm9837; let u2 := hm9844; let u3 := hm9884; let u4 := hm9901; let u5 := hm9915; let u6 := hm9921; let u7 := hm9950; let u8 := hm9977; let u9 := of_f (fun u_h => c10064 u_h); let u10 := R.transF1 (R.symm 14 27 u9) u2; let u11 := R.transF1 (R.symm 14 27 u9) u0; let u12 := R.transF1 (R.symm 14 27 u9) u8; let u13 := of_t (fun u_h => c10074 u_h); let u14 := R.symm 19 3 (r4_4 hr9841 (R.symmF u3) (R.symmF u11) (R.symmF u13) (R.symmF u6) (R.symmF u7)); let u15 := R.transF1 (R.symm 3 19 u14) u5; let u16 := R.transF1 (R.symm 3 19 u14) (R.symmF u4); let u17 := of_f (fun u_h => c10049 u15 u_h u10); let u18 := of_f (fun u_h => c10039 u16 u_h u12); R.transC u17 (R.symm 4 27 u18) u1

theorem bad24_119 : ¬ PathGood 2 4 (codeToTourney 8 80) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 80 c
  have hm9854 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm9882 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm9925 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9865 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9955 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10020 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9938 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm9890 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9940 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9947 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9911 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm9979 : R.eq 6 15 = false := R.symmF (hm2_of hnomono 6 0 4 rfl)
  have hm9862 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9878 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9910 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9928 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm9945 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9980 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm10016 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm10033 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9832 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm10000 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm10017 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9846 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm10018 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10031 : R.eq 15 27 = false := R.symmF (hm2_of hnomono 7 6 0 rfl)
  have hm9873 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm10027 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9880 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9964 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9848 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9884 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm10012 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9897 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm9912 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm10021 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9982 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10008 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9863 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9891 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm9931 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm9939 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9943 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9990 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10010 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9932 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9981 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9977 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hr9867 : R.eq 20 10 = false → R.eq 20 6 = false → R.eq 20 9 = false → R.eq 10 6 = false → R.eq 10 9 = false → R.eq 6 9 = false → False := hr4_of hnorain 6 5 0 4 3 rfl
  have hr9889 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 4 3 2 1 rfl
  have hr9894 : R.eq 20 10 = false → R.eq 20 6 = false → R.eq 20 7 = false → R.eq 10 6 = false → R.eq 10 7 = false → R.eq 6 7 = false → False := hr4_of hnorain 6 5 0 4 1 rfl
  have hr9905 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 2 = false → R.eq 20 12 = false → R.eq 20 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 7 6 5 2 1 rfl
  have hr9923 : R.eq 15 6 = false → R.eq 15 7 = false → R.eq 15 4 = false → R.eq 6 7 = false → R.eq 6 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 6 0 4 1 3 rfl
  have hr9935 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr9951 : R.eq 20 11 = false → R.eq 20 4 = false → R.eq 20 3 = false → R.eq 11 4 = false → R.eq 11 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 6 5 1 3 0 rfl
  have hr9952 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 6 = false → R.eq 11 0 = false → R.eq 11 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 6 5 1 0 4 rfl
  have hr9953 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr9963 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr9968 : R.eq 27 15 = false → R.eq 27 6 = false → R.eq 27 7 = false → R.eq 15 6 = false → R.eq 15 7 = false → R.eq 6 7 = false → False := hr4_of hnorain 7 6 0 4 1 rfl
  have hr9970 : R.eq 14 7 = false → R.eq 14 4 = false → R.eq 14 5 = false → R.eq 7 4 = false → R.eq 7 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 5 4 1 3 2 rfl
  have hr9972 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9975 : R.eq 27 15 = false → R.eq 27 6 = false → R.eq 27 9 = false → R.eq 15 6 = false → R.eq 15 9 = false → R.eq 6 9 = false → False := hr4_of hnorain 7 6 0 4 3 rfl
  have hr9987 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr9992 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 6 = false → R.eq 17 1 = false → R.eq 17 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 7 6 2 0 4 rfl
  have hr10005 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 4 = false → R.eq 19 7 = false → R.eq 19 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 7 6 4 1 3 rfl
  have hr10007 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 4 = false → R.eq 20 11 = false → R.eq 20 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 7 6 5 1 3 rfl
  have hr10011 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 6 = false → R.eq 13 3 = false → R.eq 13 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 6 5 3 0 4 rfl
  have hr10034 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 4 2 1 0 rfl
  have hr9829 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9871 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 6 = false → R.eq 16 0 = false → R.eq 16 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 7 6 1 0 4 rfl
  have hr9857 : R.eq 27 16 = false → R.eq 27 4 = false → R.eq 27 3 = false → R.eq 16 4 = false → R.eq 16 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 7 6 1 3 0 rfl
  have hr9834 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have hr9844 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr9852 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 6 = false → R.eq 18 3 = false → R.eq 18 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 7 6 3 0 4 rfl
  have hr9840 : R.eq 6 8 = false → R.eq 6 2 = false → R.eq 6 4 = false → R.eq 8 2 = false → R.eq 8 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 0 4 2 1 3 rfl
  have hr9859 : R.eq 19 7 = false → R.eq 19 4 = false → R.eq 19 5 = false → R.eq 7 4 = false → R.eq 7 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 6 4 1 3 2 rfl
  have c10036 : R.eq 6 20 = false → R.eq 9 10 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9882; let u2 := hm9925; hr9867 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10042 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9955; let u2 := hm10020; hr9889 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10045 : R.eq 6 20 = false → R.eq 7 10 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9925; let u2 := hm9938; hr9894 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10055 : R.eq 2 20 = false → R.eq 2 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9890; let u1 := hm9940; let u2 := hm9947; hr9905 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10065 : R.eq 4 6 = false → R.eq 4 15 = false → R.eq 7 15 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9938; let u2 := hm9979; hr9923 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10070 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9878; let u2 := hm9910; hr9935 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10080 : R.eq 3 11 = false → R.eq 3 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9928; let u1 := hm9945; let u2 := hm9980; hr9951 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10081 : R.eq 0 20 = false → R.eq 6 11 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm9945; let u1 := hm10016; let u2 := hm10033; hr9952 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10082 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm10000; let u2 := hm10017; hr9953 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10089 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm10018; let u2 := hm10020; hr9963 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10093 : R.eq 6 27 = false → R.eq 7 15 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9938; let u1 := hm9979; let u2 := hm10031; hr9968 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10095 : R.eq 4 14 = false → R.eq 5 7 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9873; let u1 := hm9911; let u2 := hm10027; hr9970 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10097 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm9910; let u2 := hm9964; hr9972 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10099 : R.eq 6 27 = false → R.eq 9 15 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9882; let u1 := hm9979; let u2 := hm10031; hr9975 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10105 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9940; let u1 := hm10017; let u2 := hm10027; hr9987 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10109 : R.eq 1 27 = false → R.eq 6 17 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9884; let u2 := hm10012; hr9992 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10120 : R.eq 4 19 = false → R.eq 4 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm9910; let u2 := hm9911; hr10005 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10122 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9940; let u1 := hm9945; let u2 := hm9980; hr10007 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10123 : R.eq 3 20 = false → R.eq 6 13 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm9897; let u1 := hm9912; let u2 := hm10021; hr10011 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10135 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm9878; let u1 := hm9982; let u2 := hm10008; hr10034 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10138 : R.eq 7 27 = true → R.eq 11 27 = false → False := fun a0 a1 => let u0 := hm9863; let u1 := hm9865; let u2 := hm9891; let u3 := hm9897; let u4 := hm9911; let u5 := hm9912; let u6 := hm9928; let u7 := hm9931; let u8 := hm9938; let u9 := hm9939; let u10 := hm9940; let u11 := hm9943; let u12 := hm9945; let u13 := hm9964; let u14 := hm9979; let u15 := hm9990; let u16 := hm10000; let u17 := hm10010; let u18 := hm10012; let u19 := hm10016; let u20 := hm10017; let u21 := hm10020; let u22 := hm10021; let u23 := hm10027; let u24 := hm10031; let u25 := hm10033; let u26 := R.transF1 (R.symm 7 27 a0) u8; let u27 := R.transF2 (R.symm 7 27 a0) (R.symmF u24); let u28 := R.transF1 (R.symm 7 27 a0) (R.symmF u23); let u29 := R.transF1 (R.symm 7 27 a0) u13; let u30 := R.symm 20 0 (r4_4 hr9829 (R.symmF u10) (R.symmF a1) (R.symmF u29) (R.symmF u12) (R.symmF u25)); let u31 := R.symm 16 6 (r4_4 hr9871 (R.symmF u9) (R.symmF u29) (R.symmF u26) (R.symmF u11) u19); let u32 := R.transF1 (R.symm 0 20 u30) (R.symmF u19); let u33 := R.transF1 (R.symm 6 16 u31) u3; let u34 := R.transF1 u31 u2; let u35 := of_f (fun u_h => c10065 u34 u_h u27); let u36 := R.transF1 (R.symm 7 27 a0) u4; let u37 := R.symm 27 3 (r4_2 hr9857 (R.symmF u9) (R.symmF u36) (R.symmF u2) (R.symmF u33) (R.symmF u6)); let u38 := R.transF2 (R.symm 3 27 u37) (R.symmF u10); let u39 := R.transF2 (R.symm 3 27 u37) (R.symmF u28); let u40 := R.transF1 (R.symm 3 27 u37) (R.symmF u5); let u41 := R.transF1 (R.symm 3 27 u37) (R.symmF u16); let u42 := of_f (fun u_h => c10082 u39 u38 u_h); let u43 := of_f (fun u_h => c10123 u38 u_h u32); let u44 := of_f (fun u_h => c10099 u26 u_h u41); let u45 := R.transF1 (R.symm 9 20 u42) u1; let u46 := R.trans 4 15 9 u35 (R.symm 9 15 u44); let u47 := R.symm 27 5 (r4_2 hr9834 (R.symmF u10) (R.symmF u40) (R.symmF u22) (R.symmF u45) (R.symmF u15)); let u48 := R.transF1 (R.symm 4 9 u46) u7; let u49 := R.transF1 (R.symm 5 27 u47) u17; let u50 := R.transF1 (R.symm 9 20 u42) u48; let u51 := of_f (fun u_h => c10109 u49 u_h u26); let u52 := R.symm 13 2 (r4_4 hr9844 (R.symmF u22) (R.symmF u45) (R.symmF u50) (R.symmF u15) (R.symmF u21)); let u53 := R.transF1 u51 u0; R.transC u52 (R.symm 6 13 u43) u53
  have c10139 : R.eq 11 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9863; let u1 := hm9873; let u2 := hm9897; let u3 := hm9911; let u4 := hm9928; let u5 := hm9932; let u6 := hm9938; let u7 := hm9940; let u8 := hm9945; let u9 := hm9947; let u10 := hm9964; let u11 := hm9980; let u12 := hm9981; let u13 := hm9982; let u14 := hm10012; let u15 := hm10016; let u16 := hm10017; let u17 := hm10018; let u18 := hm10020; let u19 := hm10027; let u20 := hm10033; let u21 := of_t (fun u_h => c10138 u_h a0); let u22 := of_f (fun u_h => c10105 u_h u21 a1); let u23 := R.transF1 (R.symm 7 20 u22) u10; let u24 := R.symm 27 0 (r4_2 hr9829 (R.symmF u7) (R.symmF a0) (R.symmF u8) (R.symmF u23) (R.symmF u20)); let u25 := R.transF1 (R.symm 0 27 u24) (R.symmF u15); let u26 := R.transF1 (R.symm 0 27 u24) (R.symmF u13); let u27 := R.transF1 (R.symm 7 20 u22) u6; let u28 := R.transF1 (R.symm 7 20 u22) u3; let u29 := of_f (fun u_h => c10081 u23 u_h u27); let u30 := of_f (fun u_h => c10122 u28 u_h a0); let u31 := R.transF1 (R.symm 6 11 u29) u2; let u32 := R.transF1 (R.symm 4 27 u30) u4; let u33 := R.transF1 (R.symm 4 27 u30) (R.symmF u1); let u34 := of_f (fun u_h => c10080 u31 u_h u28); let u35 := R.symm 18 6 (r4_4 hr9852 (R.symmF u17) (R.symmF u32) (R.symmF u25) (R.symmF u12) u2); let u36 := of_f (fun u_h => c10089 u_h u26 u33); let u37 := R.transF1 (R.symm 3 20 u34) (R.symmF u12); let u38 := R.trans 2 18 6 u36 (R.symm 6 18 u35); let u39 := R.transF2 u38 u0; let u40 := of_f (fun u_h => c10109 u_h u39 u25); let u41 := R.transF2 (R.symm 2 18 u36) u37; let u42 := R.transF1 (R.symm 1 27 u40) (R.symmF u5); c10055 u41 u26 u42
  have c10140 : R.eq 7 27 = false → R.eq 11 27 = true → False := fun a0 a1 => let u0 := hm9862; let u1 := hm9873; let u2 := hm9878; let u3 := hm9882; let u4 := hm9931; let u5 := hm9955; let u6 := hm9977; let u7 := hm9980; let u8 := hm10016; let u9 := hm10020; let u10 := hm10033; let u11 := R.transF1 (R.symm 11 27 a1) u10; let u12 := R.transF1 (R.symm 11 27 a1) u7; let u13 := of_f (fun u_h => c10097 u_h u11 a0); let u14 := of_f (fun u_h => c10120 u_h u12 a0); let u15 := R.transF1 (R.symm 4 19 u14) u4; let u16 := R.transF1 (R.symm 0 19 u13) (R.symmF u8); let u17 := R.transF2 (R.symm 4 19 u14) (R.symmF u16); let u18 := R.transF2 (R.symm 4 19 u14) (R.symmF u0); let u19 := R.transF1 (R.symm 4 19 u14) (R.symmF u1); let u20 := R.symm 6 2 (r4_1 hr9840 u6 (R.symmF u17) (R.symmF u2) (R.symmF u18) u4); let u21 := of_f (fun u_h => c10042 u_h u15 u19); R.transC (R.symm 2 6 u20) u21 u3
  have c10141 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9863; let u1 := hm9865; let u2 := hm9882; let u3 := hm9891; let u4 := hm9897; let u5 := hm9912; let u6 := hm9928; let u7 := hm9931; let u8 := hm9938; let u9 := hm9939; let u10 := hm9940; let u11 := hm9943; let u12 := hm9979; let u13 := hm9980; let u14 := hm9990; let u15 := hm10000; let u16 := hm10010; let u17 := hm10012; let u18 := hm10016; let u19 := hm10017; let u20 := hm10020; let u21 := hm10021; let u22 := hm10031; let u23 := hm10033; let u24 := of_f (fun u_h => c10139 u_h a0); let u25 := of_f (fun u_h => c10140 u_h u24); let u26 := R.transF1 (R.symm 11 27 u24) u23; let u27 := R.transF1 (R.symm 11 27 u24) u13; let u28 := R.transF1 (R.symm 7 27 u25) u8; let u29 := R.transF2 (R.symm 7 27 u25) (R.symmF u22); let u30 := R.symm 16 6 (r4_4 hr9871 (R.symmF u9) (R.symmF u26) (R.symmF u28) (R.symmF u11) u18); let u31 := R.transF1 (R.symm 6 16 u30) u4; let u32 := R.transF1 u30 u3; let u33 := R.symm 27 3 (r4_2 hr9857 (R.symmF u9) (R.symmF u27) (R.symmF u3) (R.symmF u31) (R.symmF u6)); let u34 := of_f (fun u_h => c10065 u32 u_h u29); let u35 := R.transF2 (R.symm 3 27 u33) (R.symmF u10); let u36 := R.transF2 (R.symm 3 27 u33) (R.symmF a0); let u37 := R.transF1 (R.symm 3 27 u33) (R.symmF u5); let u38 := R.transF1 (R.symm 3 27 u33) (R.symmF u15); let u39 := of_f (fun u_h => c10099 u28 u_h u38); let u40 := R.trans 4 15 9 u34 (R.symm 9 15 u39); let u41 := of_f (fun u_h => c10082 u36 u35 u_h); let u42 := R.transF1 (R.symm 4 9 u40) u7; let u43 := R.transF1 (R.symm 9 20 u41) u2; let u44 := R.transF1 (R.symm 9 20 u41) u42; let u45 := R.transF1 (R.symm 9 20 u41) u1; let u46 := of_f (fun u_h => c10123 u35 u_h u43); let u47 := R.symm 27 5 (r4_2 hr9834 (R.symmF u10) (R.symmF u37) (R.symmF u21) (R.symmF u45) (R.symmF u14)); let u48 := R.symm 13 2 (r4_4 hr9844 (R.symmF u21) (R.symmF u45) (R.symmF u44) (R.symmF u14) (R.symmF u20)); let u49 := R.transF1 (R.symm 5 27 u47) u16; let u50 := R.trans 2 13 6 u48 (R.symm 6 13 u46); let u51 := of_f (fun u_h => c10109 u49 u_h u28); R.transC u50 u51 u0
  have c10152 : R.eq 0 27 = false → False := fun a0 => let u0 := hm9862; let u1 := hm9865; let u2 := hm9882; let u3 := hm9925; let u4 := hm9931; let u5 := hm9938; let u6 := hm9940; let u7 := hm9945; let u8 := hm9955; let u9 := hm9964; let u10 := hm10016; let u11 := hm10020; let u12 := hm10027; let u13 := hm10033; let u14 := of_f (fun u_h => c10141 u_h); let u15 := R.transF1 (R.symm 14 27 u14) u12; let u16 := of_t (fun u_h => c10140 u15 u_h); let u17 := R.transF1 u14 a0; let u18 := of_f (fun u_h => c10097 u_h a0 u15); let u19 := R.symm 20 0 (r4_4 hr9829 (R.symmF u6) (R.symmF u16) (R.symmF a0) (R.symmF u7) (R.symmF u13)); let u20 := R.transF2 (R.symm 0 19 u18) (R.symmF u8); let u21 := R.transF2 (R.symm 0 19 u18) (R.symmF u0); let u22 := R.transF1 (R.symm 0 20 u19) (R.symmF u10); let u23 := R.transF1 (R.symm 0 20 u19) (R.symmF u20); let u24 := R.transF1 (R.symm 0 20 u19) (R.symmF u9); let u25 := of_f (fun u_h => c10135 u21 u17 u_h); let u26 := of_f (fun u_h => c10036 u22 u_h u23); let u27 := of_f (fun u_h => c10045 u22 u_h u24); let u28 := R.transF1 (R.symm 2 14 u25) (R.symmF u4); let u29 := R.transF1 (R.symm 2 14 u25) (R.symmF u11); let u30 := R.transF1 (R.symm 9 10 u26) u1; let u31 := R.transF1 u27 u30; c10095 u28 u31 u29
  exact let u0 := hm9832; let u1 := hm9865; let u2 := hm9873; let u3 := hm9880; let u4 := hm9911; let u5 := hm9931; let u6 := hm9979; let u7 := hm9982; let u8 := hm10008; let u9 := hm10016; let u10 := hm10020; let u11 := hm10027; let u12 := hm10031; let u13 := of_f (fun u_h => c10141 u_h); let u14 := R.transF1 (R.symm 14 27 u13) u0; let u15 := R.transF1 (R.symm 14 27 u13) u8; let u16 := R.transF1 (R.symm 14 27 u13) u11; let u17 := of_f (fun u_h => c10152 u_h); let u18 := R.transF1 (R.symm 0 27 u17) (R.symmF u9); let u19 := R.transF1 (R.symm 0 27 u17) (R.symmF u7); let u20 := of_f (fun u_h => c10099 u18 u_h u14); let u21 := of_f (fun u_h => c10093 u18 u_h u16); let u22 := of_f (fun u_h => c10070 u_h u19 u15); let u23 := R.transF1 (R.symm 9 15 u20) u1; let u24 := R.transF1 u21 u23; let u25 := R.transF1 (R.symm 2 19 u22) (R.symmF u5); let u26 := R.transF1 (R.symm 2 19 u22) (R.symmF u10); hr9859 (R.symmF u3) (R.symmF u25) (R.symmF u26) (R.symmF u4) (R.symmF u24) u2

theorem bad24_120 : ¬ PathGood 2 4 (codeToTourney 8 1040) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 1040 c
  have hm9862 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9944 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm10033 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9878 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm10028 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm10032 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm9831 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm9986 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm10025 : R.eq 10 15 = false := R.symmF (hm2_of hnomono 6 0 5 rfl)
  have hm9832 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9869 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm10044 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9884 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm10048 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9865 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm9958 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9886 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9941 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm9845 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm10042 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10022 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9891 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9916 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9970 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9939 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm9953 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9955 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9952 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10040 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9957 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9973 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm9854 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm9928 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9901 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9918 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm9989 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9993 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm10002 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10045 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm10061 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9871 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9987 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9847 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9902 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm9919 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm10011 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm10054 : R.eq 15 27 = false := R.symmF (hm2_of hnomono 7 6 0 rfl)
  have hm9849 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9861 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9962 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hr9876 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 4 = false → R.eq 17 2 = false → R.eq 17 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 7 6 2 1 3 rfl
  have hr9888 : R.eq 4 5 = false → R.eq 4 1 = false → R.eq 4 10 = false → R.eq 5 1 = false → R.eq 5 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 1 3 2 0 5 rfl
  have hr9889 : R.eq 15 10 = false → R.eq 15 11 = false → R.eq 15 4 = false → R.eq 10 11 = false → R.eq 10 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 6 0 5 1 3 rfl
  have hr9894 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 4 3 2 1 rfl
  have hr9896 : R.eq 15 10 = false → R.eq 15 14 = false → R.eq 15 7 = false → R.eq 10 14 = false → R.eq 10 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 6 0 5 4 1 rfl
  have hr9913 : R.eq 10 12 = false → R.eq 10 2 = false → R.eq 10 4 = false → R.eq 12 2 = false → R.eq 12 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 0 5 2 1 3 rfl
  have hr9964 : R.eq 8 2 = false → R.eq 8 4 = false → R.eq 8 3 = false → R.eq 2 4 = false → R.eq 2 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 4 2 1 3 0 rfl
  have hr9969 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr9972 : R.eq 15 10 = false → R.eq 15 14 = false → R.eq 15 8 = false → R.eq 10 14 = false → R.eq 10 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 6 0 5 4 2 rfl
  have hr9983 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9997 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 10 = false → R.eq 16 0 = false → R.eq 16 10 = false → R.eq 0 10 = false → False := hr4_of hnorain 7 6 1 0 5 rfl
  have hr9998 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr10000 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10020 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 4 = false → R.eq 20 11 = false → R.eq 20 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 7 6 5 1 3 rfl
  have hr10046 : R.eq 4 3 = false → R.eq 4 10 = false → R.eq 4 14 = false → R.eq 3 10 = false → R.eq 3 14 = false → R.eq 10 14 = false → False := hr4_of hnorain 1 3 0 5 4 rfl
  have hr10058 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 10 = false → R.eq 19 6 = false → R.eq 19 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 7 6 4 0 5 rfl
  have hr9829 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9842 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr9937 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 10 = false → R.eq 18 3 = false → R.eq 18 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 7 6 3 0 5 rfl
  have hr9840 : R.eq 27 15 = false → R.eq 27 10 = false → R.eq 27 14 = false → R.eq 15 10 = false → R.eq 15 14 = false → R.eq 10 14 = false → False := hr4_of hnorain 7 6 0 5 4 rfl
  have hr9857 : R.eq 27 16 = false → R.eq 27 4 = false → R.eq 27 3 = false → R.eq 16 4 = false → R.eq 16 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 7 6 1 3 0 rfl
  have hr9834 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have hr9844 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 3 = false → R.eq 19 9 = false → R.eq 19 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 7 6 4 3 0 rfl
  have c10069 : R.eq 2 27 = false → R.eq 4 17 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9944; let u2 := hm10033; hr9876 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10074 : R.eq 1 4 = false → R.eq 4 10 = false → R.eq 5 10 = false → False := fun a0 a1 a2 => let u0 := hm9878; let u1 := hm10028; let u2 := hm10032; hr9888 u0 (R.symmF a0) a1 (R.symmF u1) a2 u2
  have c10075 : R.eq 4 10 = false → R.eq 4 15 = false → R.eq 11 15 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9986; let u2 := hm10025; hr9889 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c10078 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9869; let u2 := hm10044; hr9894 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10080 : R.eq 7 10 = false → R.eq 7 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm9884; let u1 := hm10025; let u2 := hm10048; hr9896 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10088 : R.eq 2 10 = false → R.eq 4 10 = false → R.eq 4 12 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9944; let u2 := hm9958; hr9913 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c10114 : R.eq 2 3 = false → R.eq 3 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm9886; let u1 := hm9941; let u2 := hm9944; hr9964 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u1)
  have c10117 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm10042; let u2 := hm10044; hr9969 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10119 : R.eq 8 10 = false → R.eq 8 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm9884; let u1 := hm10022; let u2 := hm10025; hr9972 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c10128 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9891; let u1 := hm9916; let u2 := hm9970; hr9983 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10137 : R.eq 0 27 = false → R.eq 10 16 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9939; let u1 := hm9953; let u2 := hm9955; hr9997 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10138 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9952; let u2 := hm10040; hr9998 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10140 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9952; let u1 := hm10040; let u2 := hm10048; hr10000 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10158 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9952; let u1 := hm9957; let u2 := hm9986; hr10020 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10173 : R.eq 3 14 = false → R.eq 4 10 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9884; let u1 := hm9941; let u2 := hm9973; hr10046 (R.symmF u1) a1 a2 u2 a0 u0
  have c10182 : R.eq 6 27 = false → R.eq 10 19 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9916; let u2 := hm9928; hr10058 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10189 : R.eq 7 27 = true → R.eq 11 27 = false → False := fun a0 a1 => let u0 := hm9878; let u1 := hm9901; let u2 := hm9918; let u3 := hm9939; let u4 := hm9944; let u5 := hm9952; let u6 := hm9957; let u7 := hm9958; let u8 := hm9970; let u9 := hm9989; let u10 := hm9993; let u11 := hm10002; let u12 := hm10044; let u13 := hm10045; let u14 := hm10061; let u15 := R.transF1 (R.symm 7 27 a0) u8; let u16 := R.symm 20 0 (r4_4 hr9829 (R.symmF u5) (R.symmF a1) (R.symmF u15) (R.symmF u6) (R.symmF u14)); let u17 := R.transF1 (R.symm 7 27 a0) u2; let u18 := of_f (fun u_h => c10158 u_h u17 a1); let u19 := R.transF1 (R.symm 0 20 u16) (R.symmF u3); let u20 := R.transF1 (R.symm 0 20 u16) (R.symmF u9); let u21 := R.transF2 (R.symm 4 20 u18) (R.symmF u19); let u22 := R.transF2 (R.symm 4 20 u18) (R.symmF u1); let u23 := R.transF1 (R.symm 4 20 u18) (R.symmF u0); let u24 := R.symm 13 2 (r4_4 hr9842 (R.symmF u13) (R.symmF u23) (R.symmF u20) (R.symmF u11) (R.symmF u12)); let u25 := of_f (fun u_h => c10088 u_h u21 u22); R.transC (R.symm 2 10 u25) u24 u10
  have c10190 : R.eq 11 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9845; let u1 := hm9871; let u2 := hm9878; let u3 := hm9918; let u4 := hm9939; let u5 := hm9941; let u6 := hm9952; let u7 := hm9957; let u8 := hm9970; let u9 := hm9973; let u10 := hm9987; let u11 := hm9989; let u12 := hm10022; let u13 := hm10028; let u14 := hm10032; let u15 := hm10040; let u16 := hm10042; let u17 := hm10044; let u18 := hm10048; let u19 := hm10061; let u20 := of_t (fun u_h => c10189 u_h a0); let u21 := of_f (fun u_h => c10140 u_h u20 a1); let u22 := R.transF1 (R.symm 7 20 u21) u8; let u23 := R.transF1 (R.symm 7 20 u21) u3; let u24 := R.symm 27 0 (r4_2 hr9829 (R.symmF u6) (R.symmF a0) (R.symmF u7) (R.symmF u22) (R.symmF u19)); let u25 := R.transF1 (R.symm 0 27 u24) (R.symmF u11); let u26 := of_f (fun u_h => c10158 u23 u_h a0); let u27 := R.transF1 (R.symm 0 27 u24) (R.symmF u4); let u28 := R.transF1 (R.symm 4 27 u26) u5; let u29 := R.transF2 (R.symm 4 27 u26) (R.symmF u27); let u30 := R.transF2 (R.symm 4 27 u26) (R.symmF a1); let u31 := R.transF1 (R.symm 4 27 u26) (R.symmF u2); let u32 := R.symm 18 10 (r4_4 hr9937 (R.symmF u16) (R.symmF u28) (R.symmF u27) (R.symmF u10) u9); let u33 := of_f (fun u_h => c10173 u_h u29 u30); let u34 := of_f (fun u_h => c10117 u_h u25 u31); let u35 := R.transF1 u32 u0; let u36 := of_f (fun u_h => c10074 u_h u29 u35); let u37 := R.transF2 (R.symm 3 14 u33) (R.symmF u12); let u38 := R.transF2 (R.symm 2 18 u34) (R.symmF u10); let u39 := of_f (fun u_h => c10114 u38 u37 u_h); R.transC u36 u39 u1
  have c10191 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9831; let u1 := hm9847; let u2 := hm9869; let u3 := hm9878; let u4 := hm9884; let u5 := hm9902; let u6 := hm9919; let u7 := hm9941; let u8 := hm9944; let u9 := hm9952; let u10 := hm9953; let u11 := hm9973; let u12 := hm9986; let u13 := hm10002; let u14 := hm10011; let u15 := hm10025; let u16 := hm10028; let u17 := hm10032; let u18 := hm10033; let u19 := hm10040; let u20 := hm10044; let u21 := hm10045; let u22 := hm10054; let u23 := hm10061; let u24 := of_f (fun u_h => c10190 u_h a0); let u25 := R.transF1 (R.symm 11 27 u24) u23; let u26 := R.transF1 (R.symm 11 27 u24) u0; let u27 := R.transF2 (R.symm 11 27 u24) (R.symmF u22); let u28 := R.transF1 (R.symm 11 27 u24) u12; let u29 := of_f (fun u_h => c10137 u25 u_h u26); let u30 := R.symm 15 14 (r4_4 hr9840 (R.symmF u22) (R.symmF u26) (R.symmF a0) (R.symmF u15) u4); let u31 := R.transF1 (R.symm 10 16 u29) u11; let u32 := R.transF1 u29 u5; let u33 := R.symm 27 3 (r4_2 hr9857 (R.symmF u10) (R.symmF u28) (R.symmF u5) (R.symmF u31) (R.symmF u7)); let u34 := of_f (fun u_h => c10075 u32 u_h u27); let u35 := R.transF1 (R.symm 3 27 u33) (R.symmF u6); let u36 := R.transF1 (R.symm 3 27 u33) (R.symmF u14); let u37 := R.transF1 (R.symm 4 15 u34) u8; let u38 := R.transF1 (R.symm 4 15 u34) (R.symmF u3); let u39 := of_f (fun u_h => c10138 u_h u36 a0); let u40 := R.transF1 u30 u37; let u41 := R.transF1 u30 u38; let u42 := R.transF1 (R.symm 9 20 u39) u2; let u43 := of_f (fun u_h => c10078 u_h u40 u41); let u44 := R.symm 27 5 (r4_2 hr9834 (R.symmF u9) (R.symmF u35) (R.symmF u21) (R.symmF u42) (R.symmF u13)); let u45 := R.transF2 (R.symm 2 9 u43) u36; let u46 := R.transF2 (R.symm 5 27 u44) (R.symmF u26); let u47 := of_f (fun u_h => c10069 u45 u_h u28); let u48 := of_f (fun u_h => c10074 u_h u32 u46); R.transC u48 u47 u1
  exact let u0 := hm9832; let u1 := hm9849; let u2 := hm9861; let u3 := hm9884; let u4 := hm9891; let u5 := hm9916; let u6 := hm9918; let u7 := hm9939; let u8 := hm9962; let u9 := hm9973; let u10 := hm9989; let u11 := hm10011; let u12 := hm10022; let u13 := hm10025; let u14 := hm10048; let u15 := hm10054; let u16 := of_f (fun u_h => c10191 u_h); let u17 := R.transF1 (R.symm 14 27 u16) u1; let u18 := R.transF1 (R.symm 14 27 u16) u3; let u19 := R.transF2 (R.symm 14 27 u16) (R.symmF u15); let u20 := R.transF1 (R.symm 14 27 u16) u0; let u21 := R.transF1 (R.symm 14 27 u16) u14; let u22 := R.transF1 (R.symm 14 27 u16) u12; let u23 := of_f (fun u_h => c10182 u17 u_h u18); let u24 := R.transF1 (R.symm 10 19 u23) u7; let u25 := R.transF1 (R.symm 10 19 u23) u9; let u26 := R.transF1 u23 u4; let u27 := R.transF1 u23 u2; let u28 := of_f (fun u_h => c10128 u24 u_h u21); let u29 := R.symm 27 3 (r4_2 hr9844 (R.symmF u5) (R.symmF u20) (R.symmF u8) (R.symmF u25) (R.symmF u11)); let u30 := of_f (fun u_h => c10080 u26 u_h u19); let u31 := of_f (fun u_h => c10119 u27 u_h u19); let u32 := R.transF1 (R.symm 0 27 u28) (R.symmF u10); let u33 := R.transF1 u29 u32; let u34 := R.transF2 (R.symm 3 27 u29) (R.symmF u22); let u35 := R.transF1 (R.symm 7 15 u30) u6; let u36 := R.transF1 u31 u35; c10114 u33 u34 u36

theorem bad24_121 : ¬ PathGood 2 4 (codeToTourney 8 129) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 129 c
  have hm9832 : R.eq 7 16 = false := R.symmF (hm2_of hnomono 6 1 4 rfl)
  have hm9917 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm9920 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9919 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm9839 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm9996 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9859 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9871 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9890 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9845 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9925 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm9987 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9843 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9986 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9994 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9893 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9926 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm9997 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9829 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9921 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9991 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9835 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9892 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm9862 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9939 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9847 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9901 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9989 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm9863 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9881 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9914 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9846 : R.eq 7 9 = false := hm2_of hnomono 1 4 3 rfl
  have hm9889 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9927 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9950 : R.eq 0 7 = false := hm2_of hnomono 0 1 4 rfl
  have hm9962 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9978 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9860 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9959 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9970 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9984 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hr9854 : R.eq 27 16 = false → R.eq 27 7 = false → R.eq 27 8 = false → R.eq 16 7 = false → R.eq 16 8 = false → R.eq 7 8 = false → False := hr4_of hnorain 7 6 1 4 2 rfl
  have hr9883 : R.eq 27 16 = false → R.eq 27 7 = false → R.eq 27 6 = false → R.eq 16 7 = false → R.eq 16 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 7 6 1 4 0 rfl
  have hr9911 : R.eq 5 2 = false → R.eq 5 7 = false → R.eq 5 6 = false → R.eq 2 7 = false → R.eq 2 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 3 2 1 4 0 rfl
  have hr9916 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr9935 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 7 6 2 0 1 rfl
  have hr9940 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 1 = false → R.eq 18 5 = false → R.eq 18 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 7 6 3 2 0 rfl
  have hr9943 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 5 3 0 1 rfl
  have hr9949 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr9964 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9972 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 7 = false → R.eq 18 4 = false → R.eq 18 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 7 6 3 1 4 rfl
  have hr9974 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 4 3 2 0 rfl
  have hr9976 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 7 6 5 4 0 rfl
  have hr9982 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have hr9995 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 7 6 4 0 1 rfl
  have hr10000 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 6 4 2 0 rfl
  have hr10001 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 7 6 5 2 0 rfl
  have hr9855 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 7 6 3 0 1 rfl
  have hr9834 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 7 = false → R.eq 13 4 = false → R.eq 13 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 6 5 3 1 4 rfl
  have hr9841 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr9961 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 5 3 2 0 rfl
  have c10013 : R.eq 7 27 = false → R.eq 8 16 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9917; let u2 := hm9920; hr9854 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10024 : R.eq 6 16 = false → R.eq 6 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9919; let u2 := hm9920; hr9883 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10039 : R.eq 2 6 = false → R.eq 5 6 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm9839; let u1 := hm9919; let u2 := hm9996; hr9911 (R.symmF u2) a2 a1 u0 a0 (R.symmF u1)
  have c10042 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9871; let u2 := hm9890; hr9916 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10052 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm9925; let u2 := hm9987; hr9935 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10056 : R.eq 1 18 = false → R.eq 1 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9986; let u2 := hm9994; hr9940 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10059 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm9893; let u1 := hm9926; let u2 := hm9997; hr9943 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10062 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9994; let u2 := hm9996; hr9949 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10071 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9921; let u2 := hm9991; hr9964 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10078 : R.eq 4 27 = false → R.eq 7 18 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9892; let u2 := hm9994; hr9972 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10080 : R.eq 1 9 = false → R.eq 1 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9939; let u2 := hm9986; hr9974 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10082 : R.eq 6 20 = false → R.eq 6 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9921; let u2 := hm9991; hr9976 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10085 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9862; let u2 := hm9986; hr9982 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10092 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9890; let u1 := hm9901; let u2 := hm9989; hr9995 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10094 : R.eq 1 19 = false → R.eq 1 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9863; let u2 := hm9890; hr10000 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10095 : R.eq 1 20 = false → R.eq 1 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9881; let u1 := hm9914; let u2 := hm9921; hr10001 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10105 : R.eq 9 27 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9839; let u1 := hm9846; let u2 := hm9862; let u3 := hm9889; let u4 := hm9919; let u5 := hm9925; let u6 := hm9926; let u7 := hm9927; let u8 := hm9950; let u9 := hm9962; let u10 := hm9978; let u11 := hm9986; let u12 := hm9989; let u13 := hm9991; let u14 := hm9994; let u15 := hm9996; let u16 := R.transF1 (R.symm 9 27 a0) u10; let u17 := R.transF1 (R.symm 9 27 a0) u3; let u18 := R.transF1 (R.symm 9 27 a0) u1; let u19 := R.transF1 (R.symm 9 27 a0) u2; let u20 := of_f (fun u_h => c10078 u17 u_h u18); let u21 := R.transF1 (R.symm 7 18 u20) u8; let u22 := R.transF1 (R.symm 7 18 u20) u4; let u23 := R.transF1 (R.symm 7 18 u20) u0; let u24 := R.symm 27 0 (r4_2 hr9855 (R.symmF u14) (R.symmF u16) (R.symmF u9) (R.symmF u21) (R.symmF u6)); let u25 := R.transF1 (R.symm 0 27 u24) (R.symmF u5); let u26 := of_f (fun u_h => c10062 u23 u_h u19); let u27 := R.transF1 (R.symm 0 27 u24) (R.symmF u12); let u28 := of_f (fun u_h => c10082 u_h u27 a1); let u29 := of_f (fun u_h => c10056 u_h u25 u19); let u30 := R.transF1 (R.symm 2 27 u26) (R.symmF u7); let u31 := R.transF1 (R.symm 6 20 u28) (R.symmF u22); let u32 := R.transF2 (R.symm 1 18 u29) u31; c10095 u32 u25 u30
  have c10106 : R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9839; let u1 := hm9846; let u2 := hm9860; let u3 := hm9862; let u4 := hm9889; let u5 := hm9892; let u6 := hm9919; let u7 := hm9921; let u8 := hm9925; let u9 := hm9950; let u10 := hm9959; let u11 := hm9970; let u12 := hm9978; let u13 := hm9986; let u14 := hm9987; let u15 := hm9989; let u16 := hm9991; let u17 := hm9996; let u18 := hm9997; let u19 := of_f (fun u_h => c10071 u_h a0 a1); let u20 := R.transF1 (R.symm 9 20 u19) u12; let u21 := R.transF1 (R.symm 9 20 u19) u4; let u22 := R.transF1 (R.symm 9 20 u19) u1; let u23 := R.transF1 (R.symm 9 20 u19) u3; let u24 := R.symm 13 7 (r4_4 hr9834 (R.symmF u18) (R.symmF u21) (R.symmF u22) (R.symmF u10) u5); let u25 := R.transF1 (R.symm 7 13 u24) u9; let u26 := R.transF1 (R.symm 7 13 u24) u6; let u27 := R.transF1 (R.symm 7 13 u24) u0; let u28 := of_f (fun u_h => c10059 u25 u_h u20); let u29 := R.symm 20 2 (r4_2 hr9841 (R.symmF u18) (R.symmF u23) (R.symmF u11) (R.symmF u27) (R.symmF u17)); let u30 := R.transF1 (R.symm 0 20 u28) (R.symmF u8); let u31 := R.transF1 (R.symm 0 20 u28) (R.symmF u15); let u32 := R.transF2 (R.symm 0 20 u28) u7; let u33 := R.trans 0 20 2 u28 (R.symm 2 20 u29); let u34 := R.symm 13 1 (r4_4 hr9961 (R.symmF u18) (R.symmF u23) (R.symmF u30) (R.symmF u11) (R.symmF u13)); let u35 := of_f (fun u_h => c10082 u31 u_h a1); let u36 := R.transF2 (R.symm 0 2 u33) u2; let u37 := R.transF2 (R.symm 1 13 u34) (R.symmF u26); let u38 := R.transF1 (R.symm 6 27 u35) u37; c10052 u36 u32 u38
  have c10107 : R.eq 14 27 = false → False := fun a0 => let u0 := of_t (fun u_h => c10105 u_h a0); c10106 u0 a0
  have c10116 : R.eq 1 19 = true → False := fun a0 => let u0 := hm9847; let u1 := hm9871; let u2 := hm9890; let u3 := hm9917; let u4 := hm9919; let u5 := hm9920; let u6 := hm9925; let u7 := hm9939; let u8 := hm9950; let u9 := hm9984; let u10 := hm9986; let u11 := hm9996; let u12 := of_f (fun u_h => c10107 u_h); let u13 := R.transF2 (R.symm 14 27 u12) (R.symmF u2); let u14 := R.transF1 (R.symm 14 27 u12) u0; let u15 := R.transF1 (R.symm 14 27 u12) u9; let u16 := R.transF1 (R.symm 1 19 a0) u6; let u17 := of_f (fun u_h => c10092 u16 u_h u14); let u18 := R.transF2 (R.symm 1 19 a0) (R.symmF u13); let u19 := R.transF2 (R.symm 1 19 a0) (R.symmF u7); let u20 := R.transF1 (R.symm 0 27 u17) (R.symmF u8); let u21 := of_f (fun u_h => c10085 u19 u18 u_h); let u22 := of_f (fun u_h => c10013 u20 u_h u15); let u23 := of_f (fun u_h => c10024 u_h u14 u20); let u24 := R.transF1 u12 u20; let u25 := R.transF2 (R.symm 5 14 u21) (R.symmF u0); let u26 := R.transF2 (R.symm 5 14 u21) (R.symmF u24); let u27 := of_f (fun u_h => c10039 u_h u25 u26); let u28 := R.transF1 (R.symm 8 16 u22) u1; R.transC u27 u23 u28
  exact let u0 := hm9829; let u1 := hm9847; let u2 := hm9901; let u3 := hm9919; let u4 := hm9925; let u5 := hm9950; let u6 := hm9984; let u7 := hm9986; let u8 := hm9996; let u9 := of_f (fun u_h => c10107 u_h); let u10 := R.transF1 (R.symm 14 27 u9) u1; let u11 := R.transF1 (R.symm 14 27 u9) u0; let u12 := R.transF1 (R.symm 14 27 u9) u6; let u13 := of_t (fun u_h => c10116 u_h); let u14 := of_f (fun u_h => c10094 u13 u_h u12); let u15 := R.transF1 (R.symm 1 27 u14) u4; let u16 := R.transF2 (R.symm 1 27 u14) (R.symmF u11); let u17 := of_f (fun u_h => c10092 u_h u15 u10); let u18 := of_f (fun u_h => c10080 u16 u13 u_h); let u19 := R.transF1 (R.symm 0 19 u17) (R.symmF u5); let u20 := R.transF2 (R.symm 5 19 u18) (R.symmF u2); let u21 := R.transF1 (R.symm 5 19 u18) u8; let u22 := R.transF2 (R.symm 5 19 u18) (R.symmF u19); let u23 := of_f (fun u_h => c10039 u_h u20 u22); let u24 := of_f (fun u_h => c10042 u21 u_h u12); R.transC (R.symm 2 6 u23) u24 u10

theorem bad24_122 : ¬ PathGood 2 4 (codeToTourney 8 2049) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 2049 c
  have hm9870 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9906 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9956 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9866 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9913 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm10013 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9865 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9872 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9947 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm9881 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm10006 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm10018 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9834 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9897 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm9858 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9905 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9941 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9975 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10023 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9909 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9843 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9978 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm10020 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9885 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9973 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm9920 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm10017 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm9894 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9934 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9948 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm9992 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9999 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm10011 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm10022 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm10035 : R.eq 0 11 = false := hm2_of hnomono 0 1 5 rfl
  have hm9833 : R.eq 10 11 = false := R.symmF (hm2_of hnomono 1 5 0 rfl)
  have hm9928 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9929 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm9851 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm9856 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9949 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9979 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9859 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm10026 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr9904 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 7 6 4 3 2 rfl
  have hr9921 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 11 = false → R.eq 17 2 = false → R.eq 17 11 = false → R.eq 2 11 = false → False := hr4_of hnorain 7 6 2 1 5 rfl
  have hr9923 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr9927 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr9938 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr9939 : R.eq 2 11 = false → R.eq 2 14 = false → R.eq 2 9 = false → R.eq 11 14 = false → R.eq 11 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 1 5 4 3 rfl
  have hr9952 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr9953 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 7 6 2 0 1 rfl
  have hr9958 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 4 = false → R.eq 19 9 = false → R.eq 19 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 7 6 4 3 1 rfl
  have hr9959 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 6 5 3 1 rfl
  have hr9969 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 7 6 5 3 0 rfl
  have hr9977 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 11 = false → R.eq 8 2 = false → R.eq 8 11 = false → R.eq 2 11 = false → False := hr4_of hnorain 6 4 2 1 5 rfl
  have hr9984 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9997 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 11 = false → R.eq 18 4 = false → R.eq 18 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 7 6 3 1 5 rfl
  have hr10004 : R.eq 11 14 = false → R.eq 11 9 = false → R.eq 11 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 1 5 4 3 2 rfl
  have hr10012 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 11 = false → R.eq 19 7 = false → R.eq 19 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 7 6 4 1 5 rfl
  have hr10021 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 7 6 4 0 1 rfl
  have hr10027 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 6 4 2 0 rfl
  have hr10029 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 7 6 5 2 0 rfl
  have hr9844 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have hr9830 : R.eq 3 0 = false → R.eq 3 11 = false → R.eq 3 14 = false → R.eq 0 11 = false → R.eq 0 14 = false → R.eq 11 14 = false → False := hr4_of hnorain 3 0 1 5 4 rfl
  have hr9831 : R.eq 5 2 = false → R.eq 5 11 = false → R.eq 5 10 = false → R.eq 2 11 = false → R.eq 2 10 = false → R.eq 11 10 = false → False := hr4_of hnorain 3 2 1 5 0 rfl
  have hr9864 : R.eq 5 2 = false → R.eq 5 11 = false → R.eq 5 14 = false → R.eq 2 11 = false → R.eq 2 14 = false → R.eq 11 14 = false → False := hr4_of hnorain 3 2 1 5 4 rfl
  have hr9863 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 7 6 3 0 1 rfl
  have hr9855 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 3 = false → R.eq 19 9 = false → R.eq 19 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 7 6 4 3 0 rfl
  have c10058 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9870; let u1 := hm9906; let u2 := hm9956; hr9904 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10064 : R.eq 2 27 = false → R.eq 11 17 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9866; let u1 := hm9913; let u2 := hm10013; hr9921 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10066 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9872; let u2 := hm9947; hr9923 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10070 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9881; let u1 := hm10006; let u2 := hm10018; hr9927 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10075 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9881; let u2 := hm9906; hr9938 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10076 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9897; let u2 := hm9913; hr9939 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c10084 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9870; let u2 := hm10018; hr9952 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10085 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9947; let u2 := hm10013; hr9953 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10089 : R.eq 4 19 = false → R.eq 4 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9905; let u1 := hm9906; let u2 := hm9956; hr9958 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10090 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9941; let u1 := hm9975; let u2 := hm10023; hr9959 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10098 : R.eq 3 20 = false → R.eq 3 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9909; let u1 := hm9941; let u2 := hm10023; hr9969 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10102 : R.eq 2 19 = false → R.eq 8 11 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9881; let u2 := hm9913; hr9977 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c10107 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9941; let u2 := hm10018; hr9984 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10119 : R.eq 4 27 = false → R.eq 11 18 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9978; let u2 := hm10020; hr9997 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10123 : R.eq 5 11 = false → R.eq 9 11 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9870; let u2 := hm9897; hr10004 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c10128 : R.eq 7 27 = false → R.eq 11 19 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9885; let u1 := hm9906; let u2 := hm9973; hr10012 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10133 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9906; let u1 := hm9920; let u2 := hm10017; hr10021 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10135 : R.eq 1 19 = false → R.eq 1 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9872; let u2 := hm9906; hr10027 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10137 : R.eq 1 20 = false → R.eq 1 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9894; let u1 := hm9934; let u2 := hm9941; hr10029 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10144 : R.eq 9 20 = true → R.eq 13 27 = false → False := fun a0 a1 => let u0 := hm9870; let u1 := hm9905; let u2 := hm9941; let u3 := hm9948; let u4 := hm9975; let u5 := hm9978; let u6 := hm9992; let u7 := hm9999; let u8 := hm10011; let u9 := hm10013; let u10 := hm10022; let u11 := hm10023; let u12 := hm10035; let u13 := R.transF1 (R.symm 9 20 a0) u7; let u14 := of_f (fun u_h => c10098 u13 u_h a1); let u15 := R.transF1 (R.symm 9 20 a0) u1; let u16 := of_f (fun u_h => c10090 u15 u_h a1); let u17 := R.transF1 (R.symm 9 20 a0) u0; let u18 := R.symm 27 5 (r4_2 hr9844 (R.symmF u2) (R.symmF a1) (R.symmF u11) (R.symmF u17) (R.symmF u6)); let u19 := R.transF1 (R.symm 5 27 u18) u10; let u20 := R.transF1 (R.symm 3 27 u14) u3; let u21 := R.transF1 (R.symm 4 27 u16) (R.symmF u5); let u22 := R.transF1 (R.symm 5 27 u18) u8; let u23 := of_f (fun u_h => c10064 u19 u_h u21); let u24 := of_f (fun u_h => c10085 u_h u20 u22); R.transC u24 (R.symm 11 17 u23) u12
  have c10146 : R.eq 4 20 = true → R.eq 3 20 = true → R.eq 5 20 = true → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9897; let u2 := hm9913; let u3 := hm9928; let u4 := hm9929; let u5 := hm9948; let u6 := hm9978; let u7 := hm10018; let u8 := hm10022; let u9 := hm10035; let u10 := R.transF2 (R.symm 5 20 a2) (R.symmF u7); let u11 := R.trans 4 20 5 a0 (R.symm 5 20 a2); let u12 := R.transF1 (R.symm 4 20 a0) (R.symmF u6); let u13 := R.transF2 (R.symm 3 20 a1) (R.symmF u7); let u14 := R.transF2 (R.symm 5 20 a2) (R.symmF u3); let u15 := R.transF2 u11 u6; let u16 := R.transF2 (R.symm 3 20 a1) (R.symmF u12); let u17 := r4_4 hr9830 (R.symmF u5) u16 u13 u9 u1; let u18 := r4_4 hr9831 (R.symmF u8) u15 u14 u2 (R.symmF u0); let u19 := r4_4 hr9864 (R.symmF u8) u15 u10 u2 u1; let u20 := R.transF1 (R.symm 0 14 u17) (R.symmF u4); R.transC (R.symm 2 10 u18) u19 u20
  have c10147 : R.eq 3 20 = true → R.eq 5 20 = true → R.eq 9 27 = true → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9856; let u2 := hm9905; let u3 := hm9975; let u4 := hm10018; let u5 := hm10020; let u6 := hm10023; let u7 := R.transF1 (R.symm 9 27 a2) u2; let u8 := R.transF2 (R.symm 5 20 a1) (R.symmF u4); let u9 := of_t (fun u_h => c10146 u_h a0 a1); let u10 := of_f (fun u_h => c10090 u9 u7 u_h); let u11 := R.trans 9 27 13 a2 (R.symm 13 27 u10); let u12 := R.transF1 (R.symm 13 27 u10) u0; let u13 := R.transF2 (R.symm 9 13 u11) (R.symmF u0); let u14 := of_f (fun u_h => c10119 u7 u_h u12); let u15 := of_f (fun u_h => c10123 u_h u13 u8); R.transC u15 u14 u1
  have c10148 : R.eq 5 20 = true → R.eq 9 27 = true → False := fun a0 a1 => let u0 := hm9851; let u1 := hm9856; let u2 := hm9905; let u3 := hm9999; let u4 := hm10018; let u5 := hm10020; let u6 := hm10023; let u7 := R.transF1 (R.symm 9 27 a1) u3; let u8 := R.transF1 (R.symm 9 27 a1) u2; let u9 := R.transF2 (R.symm 5 20 a0) (R.symmF u4); let u10 := of_t (fun u_h => c10147 u_h a0 a1); let u11 := of_f (fun u_h => c10098 u10 u7 u_h); let u12 := R.trans 9 27 13 a1 (R.symm 13 27 u11); let u13 := R.transF1 (R.symm 13 27 u11) u0; let u14 := R.transF2 (R.symm 9 13 u12) (R.symmF u0); let u15 := of_f (fun u_h => c10119 u8 u_h u13); let u16 := of_f (fun u_h => c10123 u_h u14 u9); R.transC u16 u15 u1
  have c10149 : R.eq 9 27 = true → False := fun a0 => let u0 := hm9851; let u1 := hm9870; let u2 := hm9872; let u3 := hm9905; let u4 := hm9941; let u5 := hm9947; let u6 := hm9948; let u7 := hm9949; let u8 := hm9979; let u9 := hm9992; let u10 := hm9999; let u11 := hm10006; let u12 := hm10018; let u13 := hm10020; let u14 := hm10022; let u15 := hm10023; let u16 := hm10035; let u17 := of_t (fun u_h => c10148 u_h a0); let u18 := R.transF1 (R.symm 9 27 a0) u10; let u19 := R.transF2 (R.symm 9 27 a0) (R.symmF u4); let u20 := R.transF1 (R.symm 9 27 a0) u3; let u21 := R.transF1 (R.symm 9 27 a0) u1; let u22 := R.symm 27 13 (r4_1 hr9844 (R.symmF u4) (R.symmF u21) (R.symmF u15) (R.symmF u17) (R.symmF u9)); let u23 := of_f (fun u_h => c10084 u_h u17 u19); let u24 := R.trans 9 27 13 a0 (R.symm 13 27 u22); let u25 := R.transF1 (R.symm 13 27 u22) u0; let u26 := R.transF1 (R.symm 5 14 u23) u14; let u27 := R.transF2 (R.symm 9 13 u24) (R.symmF u0); let u28 := of_f (fun u_h => c10119 u20 u_h u25); let u29 := of_f (fun u_h => c10076 u_h u26 u27); let u30 := R.transF1 (R.symm 11 18 u28) u16; let u31 := R.trans 2 9 27 u29 a0; let u32 := R.transF2 (R.symm 2 9 u29) u19; let u33 := R.symm 27 0 (r4_2 hr9863 (R.symmF u13) (R.symmF u18) (R.symmF u8) (R.symmF u30) (R.symmF u6)); let u34 := R.transF1 (R.symm 0 27 u33) (R.symmF u5); let u35 := R.transF1 (R.symm 2 27 u31) (R.symmF u7); let u36 := of_f (fun u_h => c10070 u26 u32 u_h); let u37 := of_f (fun u_h => c10137 u_h u34 u35); R.transC u37 (R.symm 8 20 u36) u2
  have c10150 : R.eq 13 27 = true → False := fun a0 => let u0 := hm9906; let u1 := hm9909; let u2 := hm9947; let u3 := hm9948; let u4 := hm9956; let u5 := hm9975; let u6 := hm9978; let u7 := hm9992; let u8 := hm9999; let u9 := hm10011; let u10 := hm10022; let u11 := hm10035; let u12 := of_t (fun u_h => c10149 u_h); let u13 := R.transF1 (R.symm 13 27 a0) u1; let u14 := R.transF1 (R.symm 13 27 a0) u5; let u15 := R.transF1 (R.symm 13 27 a0) u7; let u16 := of_f (fun u_h => c10058 u_h u15 u12); let u17 := R.transF1 (R.symm 5 19 u16) u9; let u18 := R.symm 19 3 (r4_4 hr9855 (R.symmF u0) (R.symmF u12) (R.symmF u13) (R.symmF u4) (R.symmF u8)); let u19 := of_f (fun u_h => c10089 u_h u14 u12); let u20 := R.transF1 (R.symm 5 19 u16) u10; let u21 := R.transF1 (R.symm 3 19 u18) u3; let u22 := R.transF1 (R.symm 4 19 u19) (R.symmF u6); let u23 := of_f (fun u_h => c10066 u_h u21 u17); let u24 := of_f (fun u_h => c10102 u20 u_h u22); R.transC u23 u24 u11
  exact let u0 := hm9859; let u1 := hm9897; let u2 := hm9906; let u3 := hm9913; let u4 := hm9947; let u5 := hm9956; let u6 := hm10006; let u7 := hm10011; let u8 := hm10018; let u9 := hm10022; let u10 := hm10026; let u11 := hm10035; let u12 := of_t (fun u_h => c10149 u_h); let u13 := of_t (fun u_h => c10150 u_h); let u14 := of_t (fun u_h => c10144 u_h u13); let u15 := of_f (fun u_h => c10107 u14 u12 u_h); let u16 := R.transF1 (R.symm 14 27 u15) u0; let u17 := R.transF1 (R.symm 14 27 u15) u10; let u18 := R.transF1 (R.symm 14 27 u15) u1; let u19 := R.transF1 (R.symm 14 27 u15) u6; let u20 := of_f (fun u_h => c10128 u17 u_h u18); let u21 := R.transF1 (R.symm 11 19 u20) u11; let u22 := R.transF1 (R.symm 11 19 u20) u3; let u23 := of_f (fun u_h => c10133 u21 u_h u16); let u24 := of_f (fun u_h => c10075 u22 u_h u19); let u25 := R.transF1 (R.symm 0 27 u23) (R.symmF u4); let u26 := R.transF1 (R.symm 2 27 u24) (R.symmF u9); let u27 := of_f (fun u_h => c10135 u_h u25 u19); let u28 := of_f (fun u_h => c10058 u_h u26 u12); R.transC u27 (R.symm 5 19 u28) u7

theorem bad24_123 : ¬ PathGood 2 4 (codeToTourney 8 261) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 261 c
  have hm9831 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9884 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9965 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9842 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm9971 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9838 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9912 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm9991 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9847 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9933 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm9986 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9849 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9956 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm9988 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm9843 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9876 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9894 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9951 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9995 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9833 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9860 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9989 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9848 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9921 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm9949 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm9916 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9997 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9983 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9850 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9872 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm9893 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9922 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm9955 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9895 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9914 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9966 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9915 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm9905 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hr9868 : R.eq 20 12 = false → R.eq 20 8 = false → R.eq 20 9 = false → R.eq 12 8 = false → R.eq 12 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 6 5 2 4 3 rfl
  have hr9869 : R.eq 17 8 = false → R.eq 17 9 = false → R.eq 17 3 = false → R.eq 8 9 = false → R.eq 8 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 2 4 3 0 rfl
  have hr9879 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 7 6 3 1 2 rfl
  have hr9881 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 7 6 3 2 4 rfl
  have hr9890 : R.eq 27 17 = false → R.eq 27 8 = false → R.eq 27 9 = false → R.eq 17 8 = false → R.eq 17 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 7 6 2 4 3 rfl
  have hr9899 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 3 = false → R.eq 8 9 = false → R.eq 8 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 5 2 4 3 0 rfl
  have hr9902 : R.eq 14 6 = false → R.eq 14 0 = false → R.eq 14 2 = false → R.eq 6 0 = false → R.eq 6 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 5 4 0 1 2 rfl
  have hr9911 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 7 6 4 1 2 rfl
  have hr9923 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr9926 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr9927 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 7 6 2 0 1 rfl
  have hr9954 : R.eq 27 17 = false → R.eq 27 8 = false → R.eq 27 6 = false → R.eq 17 8 = false → R.eq 17 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 7 6 2 4 0 rfl
  have hr9957 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9958 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 5 4 1 2 rfl
  have hr9962 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 8 = false → R.eq 20 12 = false → R.eq 20 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 7 6 5 2 4 rfl
  have hr9967 : R.eq 9 5 = false → R.eq 9 1 = false → R.eq 9 0 = false → R.eq 5 1 = false → R.eq 5 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 3 2 0 1 rfl
  have hr9977 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have hr9924 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr9835 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have c10016 : R.eq 8 20 = false → R.eq 9 12 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9884; let u2 := hm9965; hr9868 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10017 : R.eq 3 8 = false → R.eq 3 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9842; let u2 := hm9971; hr9869 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10023 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9838; let u1 := hm9912; let u2 := hm9991; hr9879 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10025 : R.eq 5 27 = false → R.eq 8 18 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9847; let u1 := hm9933; let u2 := hm9991; hr9881 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10032 : R.eq 8 27 = false → R.eq 9 17 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9842; let u2 := hm9986; hr9890 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10036 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9965; let u2 := hm9971; hr9899 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10037 : R.eq 0 14 = false → R.eq 2 6 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm9849; let u1 := hm9956; let u2 := hm9988; hr9902 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10042 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9876; let u2 := hm9894; hr9911 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10046 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9912; let u1 := hm9951; let u2 := hm9995; hr9923 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10048 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9860; let u2 := hm9989; hr9926 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10049 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9921; let u2 := hm9986; hr9927 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10067 : R.eq 6 17 = false → R.eq 6 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9842; let u1 := hm9949; let u2 := hm9986; hr9954 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10068 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9916; let u2 := hm9989; hr9957 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10069 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9989; let u2 := hm9997; hr9958 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10073 : R.eq 8 20 = false → R.eq 8 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9884; let u1 := hm9916; let u2 := hm9965; hr9962 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10076 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 1 9 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9921; let u2 := hm9983; hr9967 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10083 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9860; let u2 := hm9983; hr9977 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10108 : R.eq 9 27 = true → False := fun a0 => let u0 := hm9831; let u1 := hm9850; let u2 := hm9860; let u3 := hm9872; let u4 := hm9893; let u5 := hm9912; let u6 := hm9922; let u7 := hm9933; let u8 := hm9955; let u9 := hm9956; let u10 := hm9971; let u11 := hm9986; let u12 := hm9991; let u13 := R.transF1 (R.symm 9 27 a0) u4; let u14 := R.transF2 (R.symm 9 27 a0) (R.symmF u11); let u15 := R.transF1 (R.symm 9 27 a0) u0; let u16 := R.transF1 (R.symm 9 27 a0) u2; let u17 := of_f (fun u_h => c10025 u16 u_h u15); let u18 := R.transF1 u17 u8; let u19 := R.transF1 (R.symm 8 18 u17) u3; let u20 := of_f (fun u_h => c10017 u18 u_h u14); let u21 := of_f (fun u_h => c10023 u19 u_h u13); let u22 := R.transF1 (R.symm 3 17 u20) u6; let u23 := R.transF1 (R.symm 2 27 u21) u9; let u24 := R.transF1 (R.symm 2 27 u21) u1; c10049 u22 u23 u24
  have c10109 : R.eq 9 20 = true → False := fun a0 => let u0 := hm9831; let u1 := hm9850; let u2 := hm9860; let u3 := hm9872; let u4 := hm9884; let u5 := hm9893; let u6 := hm9895; let u7 := hm9914; let u8 := hm9921; let u9 := hm9922; let u10 := hm9933; let u11 := hm9951; let u12 := hm9956; let u13 := hm9965; let u14 := hm9966; let u15 := hm9971; let u16 := hm9995; let u17 := R.transF2 (R.symm 9 20 a0) (R.symmF u4); let u18 := R.transF1 (R.symm 9 20 a0) u5; let u19 := R.transF1 (R.symm 9 20 a0) u0; let u20 := R.transF1 (R.symm 9 20 a0) u2; let u21 := R.symm 13 8 (r4_4 hr9924 (R.symmF u16) (R.symmF u20) (R.symmF u19) (R.symmF u14) u10); let u22 := R.transF1 u21 u6; let u23 := R.transF1 (R.symm 8 13 u21) u3; let u24 := of_f (fun u_h => c10036 u22 u_h u17); let u25 := of_f (fun u_h => c10046 u23 u_h u18); let u26 := R.transF1 (R.symm 3 12 u24) u9; let u27 := R.transF1 (R.symm 2 20 u25) u12; let u28 := R.transF1 (R.symm 2 20 u25) u1; hr9835 (R.symmF u4) (R.symmF u28) (R.symmF u27) (R.symmF u7) (R.symmF u26) (R.symmF u8)
  have c10119 : R.eq 8 20 = true → False := fun a0 => let u0 := hm9848; let u1 := hm9849; let u2 := hm9872; let u3 := hm9915; let u4 := hm9916; let u5 := hm9933; let u6 := hm9956; let u7 := hm9983; let u8 := hm9986; let u9 := hm9988; let u10 := hm9989; let u11 := hm9997; let u12 := of_t (fun u_h => c10108 u_h); let u13 := of_t (fun u_h => c10109 u_h); let u14 := of_f (fun u_h => c10068 u13 u12 u_h); let u15 := R.transF1 (R.symm 14 27 u14) u1; let u16 := R.transF2 (R.symm 8 20 a0) u4; let u17 := R.transF1 (R.symm 8 20 a0) u2; let u18 := R.transF1 (R.symm 8 20 a0) u3; let u19 := R.transF1 (R.symm 8 20 a0) u5; let u20 := of_f (fun u_h => c10032 u16 u_h u12); let u21 := of_f (fun u_h => c10067 u_h u15 u16); let u22 := of_f (fun u_h => c10069 u_h u17 u18); let u23 := of_f (fun u_h => c10048 u_h u19 u13); let u24 := R.transF1 u20 u0; let u25 := R.transF1 (R.symm 6 17 u21) u9; let u26 := R.transF1 (R.symm 2 14 u22) u6; let u27 := R.transF1 u23 u26; let u28 := R.transF1 u20 u25; c10076 u27 u28 u24
  exact let u0 := hm9872; let u1 := hm9884; let u2 := hm9905; let u3 := hm9914; let u4 := hm9921; let u5 := hm9933; let u6 := hm9956; let u7 := hm9965; let u8 := hm9983; let u9 := hm9988; let u10 := hm9989; let u11 := hm9997; let u12 := of_t (fun u_h => c10108 u_h); let u13 := of_t (fun u_h => c10109 u_h); let u14 := of_f (fun u_h => c10068 u13 u12 u_h); let u15 := R.transF1 (R.symm 14 27 u14) u11; let u16 := of_t (fun u_h => c10119 u_h); let u17 := of_f (fun u_h => c10016 u16 u_h u13); let u18 := R.transF2 u17 u12; let u19 := R.transF1 u17 u3; let u20 := of_f (fun u_h => c10073 u16 u_h u18); let u21 := R.trans 8 27 14 u20 (R.symm 14 27 u14); let u22 := R.transF1 (R.symm 8 27 u20) u0; let u23 := R.transF1 (R.symm 8 14 u21) u0; let u24 := R.transF1 (R.symm 8 14 u21) u5; let u25 := of_f (fun u_h => c10042 u_h u22 u15); let u26 := of_f (fun u_h => c10083 u19 u_h u24); let u27 := R.transF2 (R.symm 2 19 u25) (R.symmF u2); let u28 := R.transF1 (R.symm 1 14 u26) u4; c10037 u28 u27 u23

theorem bad24_124 : ¬ PathGood 2 4 (codeToTourney 8 268) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 268 c
  have hm9831 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9849 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm9909 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9841 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9922 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm10008 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9853 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9947 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm9833 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9845 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9850 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9886 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9910 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9899 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm9914 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9970 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10010 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9896 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9924 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm10021 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm9956 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9928 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10007 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10014 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9983 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9929 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9931 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9935 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm9854 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9859 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9869 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9882 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm9912 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm9920 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm9933 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10005 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm10030 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9832 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm9944 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9986 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9856 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hr9877 : R.eq 17 8 = false → R.eq 17 9 = false → R.eq 17 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 2 4 3 1 rfl
  have hr9893 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 7 6 3 1 2 rfl
  have hr9894 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 7 6 3 2 4 rfl
  have hr9906 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr9921 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 7 6 4 1 2 rfl
  have hr9925 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 3 = false → R.eq 19 6 = false → R.eq 19 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 7 6 4 0 3 rfl
  have hr9938 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr9962 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 3 = false → R.eq 12 1 = false → R.eq 12 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 6 5 2 0 3 rfl
  have hr9963 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9974 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9976 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 5 4 1 2 rfl
  have hr9994 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 5 2 4 3 1 rfl
  have hr10018 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 3 = false → R.eq 16 0 = false → R.eq 16 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 7 6 1 0 3 rfl
  have hr9840 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 3 = false → R.eq 17 1 = false → R.eq 17 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 7 6 2 0 3 rfl
  have hr9830 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9934 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr9837 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 4 3 1 0 rfl
  have c10042 : R.eq 4 8 = false → R.eq 4 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9849; let u2 := hm9909; hr9877 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10052 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9841; let u1 := hm9922; let u2 := hm10008; hr9893 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10053 : R.eq 5 27 = false → R.eq 8 18 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9947; let u2 := hm10008; hr9894 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10060 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9845; let u2 := hm9909; hr9906 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10067 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9886; let u2 := hm9910; hr9921 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10069 : R.eq 3 19 = false → R.eq 3 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9899; let u1 := hm9910; let u2 := hm9914; hr9925 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10074 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9922; let u1 := hm9970; let u2 := hm10010; hr9938 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10091 : R.eq 1 20 = false → R.eq 3 12 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm9896; let u1 := hm9924; let u2 := hm10021; hr9962 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10092 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9886; let u1 := hm9910; let u2 := hm9956; hr9963 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10099 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9928; let u2 := hm10007; hr9974 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10101 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm10007; let u2 := hm10014; hr9976 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10116 : R.eq 4 8 = false → R.eq 4 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9909; let u2 := hm9983; hr9994 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c10131 : R.eq 0 27 = false → R.eq 3 16 = false → R.eq 3 27 = false → False := fun a0 a1 a2 => let u0 := hm9929; let u1 := hm9931; let u2 := hm9935; hr10018 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10146 : R.eq 9 27 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9841; let u2 := hm9854; let u3 := hm9859; let u4 := hm9869; let u5 := hm9882; let u6 := hm9909; let u7 := hm9912; let u8 := hm9920; let u9 := hm9922; let u10 := hm9928; let u11 := hm9933; let u12 := hm9935; let u13 := hm9947; let u14 := hm9956; let u15 := hm10005; let u16 := hm10007; let u17 := hm10008; let u18 := hm10014; let u19 := hm10021; let u20 := hm10030; let u21 := R.transF2 (R.symm 9 27 a0) (R.symmF u15); let u22 := R.transF1 (R.symm 9 27 a0) u6; let u23 := R.transF1 (R.symm 9 27 a0) u0; let u24 := R.transF1 (R.symm 9 27 a0) u4; let u25 := of_f (fun u_h => c10053 u24 u_h u23); let u26 := R.transF1 (R.symm 8 18 u25) u5; let u27 := R.transF1 u25 u1; let u28 := of_f (fun u_h => c10052 u26 u_h u22); let u29 := R.transF2 (R.symm 2 27 u28) (R.symmF u10); let u30 := of_f (fun u_h => c10042 u27 u_h u21); let u31 := R.transF1 (R.symm 2 27 u28) u3; let u32 := R.transF2 (R.symm 2 27 u28) (R.symmF a1); let u33 := R.transF1 (R.symm 2 27 u28) (R.symmF u7); let u34 := R.transF1 (R.symm 4 17 u30) u8; let u35 := of_f (fun u_h => c10101 u32 u29 u_h); let u36 := R.symm 27 3 (r4_2 hr9840 (R.symmF u15) (R.symmF u31) (R.symmF u2) (R.symmF u34) u19); let u37 := R.transF1 (R.symm 3 27 u36) u12; let u38 := R.transF1 (R.symm 7 20 u35) u14; hr9830 (R.symmF u10) (R.symmF u33) (R.symmF u37) (R.symmF u11) (R.symmF u38) (R.symmF u20)
  have c10147 : R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9832; let u2 := hm9859; let u3 := hm9869; let u4 := hm9882; let u5 := hm9896; let u6 := hm9909; let u7 := hm9920; let u8 := hm9928; let u9 := hm9944; let u10 := hm9947; let u11 := hm9956; let u12 := hm9970; let u13 := hm9986; let u14 := hm10007; let u15 := hm10010; let u16 := hm10021; let u17 := of_f (fun u_h => c10099 u_h a0 a1); let u18 := R.transF1 (R.symm 9 20 u17) (R.symmF u9); let u19 := R.transF2 (R.symm 9 20 u17) (R.symmF u5); let u20 := R.transF1 (R.symm 9 20 u17) u0; let u21 := R.transF1 (R.symm 9 20 u17) u6; let u22 := R.transF1 (R.symm 9 20 u17) u3; let u23 := R.symm 13 8 (r4_4 hr9934 (R.symmF u15) (R.symmF u22) (R.symmF u20) (R.symmF u13) u10); let u24 := R.transF1 (R.symm 8 13 u23) u4; let u25 := R.transF1 u23 u12; let u26 := of_f (fun u_h => c10074 u24 u_h u21); let u27 := of_f (fun u_h => c10116 u25 u_h u19); let u28 := R.transF2 (R.symm 2 20 u26) u8; let u29 := R.transF1 (R.symm 2 20 u26) u2; let u30 := R.transF2 (R.symm 2 20 u26) (R.symmF u18); let u31 := R.transF1 (R.symm 2 20 u26) (R.symmF u1); let u32 := R.transF1 (R.symm 4 12 u27) u7; let u33 := of_f (fun u_h => c10067 u30 u28 u_h); let u34 := of_f (fun u_h => c10091 u29 u32 u_h); let u35 := R.transF1 (R.symm 7 27 u33) u11; let u36 := R.transF2 (R.symm 3 20 u34) u8; let u37 := R.transF2 (R.symm 3 20 u34) (R.symmF u31); c10131 u35 u37 u36
  have c10148 : R.eq 14 27 = false → False := fun a0 => let u0 := of_t (fun u_h => c10146 u_h a0); c10147 u0 a0
  have c10157 : R.eq 3 19 = true → False := fun a0 => let u0 := hm9833; let u1 := hm9845; let u2 := hm9909; let u3 := hm9920; let u4 := hm9935; let u5 := hm9944; let u6 := hm10014; let u7 := of_f (fun u_h => c10148 u_h); let u8 := R.transF1 (R.symm 14 27 u7) u0; let u9 := R.transF1 (R.symm 14 27 u7) u6; let u10 := R.transF1 (R.symm 3 19 a0) u4; let u11 := of_f (fun u_h => c10092 u10 u_h u9); let u12 := R.transF1 (R.symm 3 19 a0) (R.symmF u3); let u13 := R.symm 9 0 (r4_4 hr9837 (R.symmF u5) (R.symmF u12) (R.symmF u10) (R.symmF u2) (R.symmF u1)); R.transC (R.symm 0 9 u13) u11 u8
  exact let u0 := hm9856; let u1 := hm9909; let u2 := hm9920; let u3 := hm9935; let u4 := hm9944; let u5 := hm10014; let u6 := of_f (fun u_h => c10148 u_h); let u7 := R.transF1 (R.symm 14 27 u6) u0; let u8 := R.transF1 (R.symm 14 27 u6) u5; let u9 := of_t (fun u_h => c10157 u_h); let u10 := of_f (fun u_h => c10069 u9 u_h u7); let u11 := R.transF1 (R.symm 3 27 u10) u3; let u12 := R.transF1 (R.symm 3 27 u10) (R.symmF u2); let u13 := R.transF1 u6 u11; let u14 := of_f (fun u_h => c10092 u_h u11 u8); let u15 := R.transF1 u6 u12; let u16 := of_f (fun u_h => c10060 u_h u13 u15); R.transC (R.symm 0 9 u16) u14 u4

theorem bad24_125 : ¬ PathGood 2 4 (codeToTourney 8 1284) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 1284 c
  have hm9835 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9895 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm10057 : R.eq 10 15 = false := R.symmF (hm2_of hnomono 6 0 5 rfl)
  have hm9864 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm9945 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm10024 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm9832 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm9897 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm9973 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9856 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9989 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm10068 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10074 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9852 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9861 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9901 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9877 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9931 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9987 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9846 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9930 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9959 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm9873 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm10036 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm10060 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm10063 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm9834 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm9941 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm9972 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10016 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10071 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm10078 : R.eq 15 27 = false := R.symmF (hm2_of hnomono 7 6 0 rfl)
  have hm9978 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9857 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9998 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9961 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm10067 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9977 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9859 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9851 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm9969 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm10064 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9831 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9841 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9914 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm10086 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm10001 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm10020 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm10044 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm10039 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10013 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hr9872 : R.eq 15 10 = false → R.eq 15 14 = false → R.eq 15 9 = false → R.eq 10 14 = false → R.eq 10 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 6 0 5 4 3 rfl
  have hr9896 : R.eq 19 6 = false → R.eq 19 10 = false → R.eq 19 13 = false → R.eq 6 10 = false → R.eq 6 13 = false → R.eq 10 13 = false → False := hr4_of hnorain 6 4 0 5 3 rfl
  have hr9899 : R.eq 27 16 = false → R.eq 27 2 = false → R.eq 27 8 = false → R.eq 16 2 = false → R.eq 16 8 = false → R.eq 2 8 = false → False := hr4_of hnorain 7 6 1 2 4 rfl
  have hr9908 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 7 6 3 2 4 rfl
  have hr9910 : R.eq 15 10 = false → R.eq 15 14 = false → R.eq 15 7 = false → R.eq 10 14 = false → R.eq 10 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 6 0 5 4 1 rfl
  have hr9919 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 4 1 2 0 rfl
  have hr9928 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 7 6 4 3 2 rfl
  have hr9937 : R.eq 9 4 = false → R.eq 9 0 = false → R.eq 9 10 = false → R.eq 4 0 = false → R.eq 4 10 = false → R.eq 0 10 = false → False := hr4_of hnorain 4 3 1 0 5 rfl
  have hr9942 : R.eq 0 10 = false → R.eq 0 12 = false → R.eq 0 8 = false → R.eq 10 12 = false → R.eq 10 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 1 0 5 2 4 rfl
  have hr9948 : R.eq 18 5 = false → R.eq 18 1 = false → R.eq 18 10 = false → R.eq 5 1 = false → R.eq 5 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 6 3 2 0 5 rfl
  have hr9952 : R.eq 10 11 = false → R.eq 10 2 = false → R.eq 10 8 = false → R.eq 11 2 = false → R.eq 11 8 = false → R.eq 2 8 = false → False := hr4_of hnorain 0 5 1 2 4 rfl
  have hr9960 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 7 6 4 1 2 rfl
  have hr9980 : R.eq 27 16 = false → R.eq 27 2 = false → R.eq 27 1 = false → R.eq 16 2 = false → R.eq 16 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 7 6 1 2 0 rfl
  have hr9992 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 6 5 3 1 rfl
  have hr10003 : R.eq 27 15 = false → R.eq 27 10 = false → R.eq 27 11 = false → R.eq 15 10 = false → R.eq 15 11 = false → R.eq 10 11 = false → False := hr4_of hnorain 7 6 0 5 1 rfl
  have hr10006 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 8 = false → R.eq 11 2 = false → R.eq 11 8 = false → R.eq 2 8 = false → False := hr4_of hnorain 6 5 1 2 4 rfl
  have hr10008 : R.eq 17 1 = false → R.eq 17 10 = false → R.eq 17 14 = false → R.eq 1 10 = false → R.eq 1 14 = false → R.eq 10 14 = false → False := hr4_of hnorain 6 2 0 5 4 rfl
  have hr10009 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr10011 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 5 4 3 1 2 rfl
  have hr10023 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr10028 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 10 = false → R.eq 16 0 = false → R.eq 16 10 = false → R.eq 0 10 = false → False := hr4_of hnorain 7 6 1 0 5 rfl
  have hr10035 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10042 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 7 6 5 4 0 rfl
  have hr10070 : R.eq 27 17 = false → R.eq 27 8 = false → R.eq 27 7 = false → R.eq 17 8 = false → R.eq 17 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 7 6 2 4 1 rfl
  have hr10076 : R.eq 9 5 = false → R.eq 9 1 = false → R.eq 9 10 = false → R.eq 5 1 = false → R.eq 5 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 4 3 2 0 5 rfl
  have hr10083 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 10 = false → R.eq 19 6 = false → R.eq 19 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 7 6 4 0 5 rfl
  have hr9830 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9849 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 2 = false → R.eq 20 11 = false → R.eq 20 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 7 6 5 1 2 rfl
  have hr9909 : R.eq 10 13 = false → R.eq 10 4 = false → R.eq 10 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 0 5 3 1 2 rfl
  have hr9957 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 10 = false → R.eq 18 3 = false → R.eq 18 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 7 6 3 0 5 rfl
  have hr9833 : R.eq 6 10 = false → R.eq 6 11 = false → R.eq 6 2 = false → R.eq 10 11 = false → R.eq 10 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 4 0 5 1 2 rfl
  have c10095 : R.eq 9 10 = false → R.eq 9 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9895; let u2 := hm10057; hr9872 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10108 : R.eq 6 13 = false → R.eq 10 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm9864; let u1 := hm9945; let u2 := hm10024; hr9896 (R.symmF u1) (R.symmF a1) (R.symmF a2) u0 a0 u2
  have c10109 : R.eq 2 27 = false → R.eq 8 16 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9897; let u2 := hm9973; hr9899 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10116 : R.eq 5 27 = false → R.eq 8 18 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9856; let u1 := hm9989; let u2 := hm10068; hr9908 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10117 : R.eq 7 10 = false → R.eq 7 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm9895; let u1 := hm10057; let u2 := hm10074; hr9910 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10123 : R.eq 1 7 = false → R.eq 1 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9861; let u2 := hm9901; hr9919 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10131 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9931; let u2 := hm9987; hr9928 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10136 : R.eq 0 9 = false → R.eq 4 10 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9930; let u2 := hm9959; hr9937 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c10139 : R.eq 0 8 = false → R.eq 0 12 = false → R.eq 8 10 = false → False := fun a0 a1 a2 => let u0 := hm9873; let u1 := hm9959; let u2 := hm10036; hr9942 u1 a1 a0 u0 (R.symmF a2) (R.symmF u2)
  have c10143 : R.eq 1 18 = false → R.eq 5 10 = false → R.eq 10 18 = false → False := fun a0 a1 a2 => let u0 := hm9856; let u1 := hm10060; let u2 := hm10063; hr9948 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c10147 : R.eq 2 10 = false → R.eq 8 10 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9897; let u2 := hm9941; hr9952 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c10152 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9901; let u2 := hm9931; hr9960 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10161 : R.eq 1 16 = false → R.eq 1 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9861; let u2 := hm9973; hr9980 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10171 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9972; let u1 := hm10016; let u2 := hm10071; hr9992 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10178 : R.eq 10 27 = false → R.eq 11 15 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm10057; let u2 := hm10078; hr10003 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10181 : R.eq 2 20 = false → R.eq 8 11 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9897; let u1 := hm9941; let u2 := hm9978; hr10006 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10183 : R.eq 1 14 = false → R.eq 10 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9895; let u2 := hm10063; hr10008 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c10184 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9901; let u1 := hm9931; let u2 := hm9998; hr10009 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10185 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9930; let u2 := hm9961; hr10011 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10193 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9972; let u2 := hm10067; hr10023 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10197 : R.eq 0 27 = false → R.eq 10 16 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9959; let u1 := hm9973; let u2 := hm9977; hr10028 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10204 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9972; let u1 := hm10067; let u2 := hm10074; hr10035 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10209 : R.eq 6 20 = false → R.eq 6 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9972; let u2 := hm10067; hr10042 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10228 : R.eq 7 17 = false → R.eq 7 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9969; let u2 := hm10064; hr10070 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10231 : R.eq 1 9 = false → R.eq 5 10 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm10060; let u2 := hm10063; hr10076 (R.symmF u0) (R.symmF a0) a2 (R.symmF u1) a1 u2
  have c10237 : R.eq 6 27 = false → R.eq 10 19 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9864; let u1 := hm9931; let u2 := hm9945; hr10083 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10245 : R.eq 7 27 = true → R.eq 11 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9841; let u2 := hm9852; let u3 := hm9914; let u4 := hm9941; let u5 := hm9959; let u6 := hm9961; let u7 := hm9972; let u8 := hm9973; let u9 := hm9977; let u10 := hm9978; let u11 := hm9989; let u12 := hm9998; let u13 := hm10016; let u14 := hm10024; let u15 := hm10036; let u16 := hm10060; let u17 := hm10063; let u18 := hm10068; let u19 := hm10071; let u20 := hm10086; let u21 := R.transF1 (R.symm 7 27 a0) u12; let u22 := R.symm 20 0 (r4_4 hr9830 (R.symmF u7) (R.symmF a1) (R.symmF u21) (R.symmF u10) (R.symmF u20)); let u23 := R.transF1 (R.symm 7 27 a0) u2; let u24 := R.symm 20 2 (r4_4 hr9849 (R.symmF u7) (R.symmF a1) (R.symmF u23) (R.symmF u10) (R.symmF u4)); let u25 := R.transF1 (R.symm 0 20 u22) (R.symmF u5); let u26 := R.transF2 (R.symm 0 20 u22) (R.symmF u3); let u27 := of_f (fun u_h => c10109 u23 u_h a2); let u28 := R.transF2 (R.symm 2 20 u24) (R.symmF u25); let u29 := R.transF2 (R.symm 2 20 u24) (R.symmF u19); let u30 := R.transF1 u27 u9; let u31 := R.transF1 (R.symm 8 16 u27) (R.symmF u0); let u32 := R.symm 10 4 (r4_1 hr9909 u14 (R.symmF u28) (R.symmF u13) (R.symmF u29) (R.symmF u6)); let u33 := R.transF2 u32 u1; let u34 := of_f (fun u_h => c10139 u30 u26 u_h); let u35 := R.transF1 (R.symm 8 10 u34) u11; let u36 := R.transF1 (R.symm 8 10 u34) (R.symmF u0); let u37 := of_f (fun u_h => c10231 u_h u35 u36); let u38 := of_f (fun u_h => c10143 u_h u35 u33); let u39 := R.transF2 (R.symm 1 18 u38) u18; let u40 := of_f (fun u_h => c10161 u_h u39 u23); R.transC (R.symm 1 9 u37) u40 u31
  have c10247 : R.eq 5 27 = false → R.eq 8 10 = false → R.eq 10 27 = false → R.eq 5 19 = false → R.eq 8 27 = false → False := fun a0 a1 a2 a3 a4 => let u0 := hm9931; let u1 := hm9987; let u2 := hm9989; let u3 := hm10001; let u4 := hm10020; let u5 := hm10044; let u6 := hm10068; let u7 := of_f (fun u_h => c10131 a3 a0 u_h); let u8 := of_f (fun u_h => c10116 a0 u_h a4); let u9 := R.transF1 (R.symm 9 27 u7) u5; let u10 := R.transF1 (R.symm 8 18 u8) (R.symmF a1); hr9957 (R.symmF u6) (R.symmF u9) (R.symmF a2) (R.symmF u4) (R.symmF u10) u3
  have c10248 : R.eq 11 27 = false → R.eq 8 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9846; let u2 := hm9852; let u3 := hm9857; let u4 := hm9877; let u5 := hm9930; let u6 := hm9931; let u7 := hm9941; let u8 := hm9959; let u9 := hm9969; let u10 := hm9972; let u11 := hm9978; let u12 := hm9998; let u13 := hm10016; let u14 := hm10039; let u15 := hm10060; let u16 := hm10067; let u17 := hm10071; let u18 := hm10074; let u19 := hm10086; let u20 := of_t (fun u_h => c10245 u_h a0 a1); let u21 := of_f (fun u_h => c10204 u_h u20 a2); let u22 := of_f (fun u_h => c10228 u_h u20 a1); let u23 := R.transF1 (R.symm 7 20 u21) u12; let u24 := R.transF1 (R.symm 7 20 u21) (R.symmF u9); let u25 := R.transF1 (R.symm 7 20 u21) u2; let u26 := R.transF1 u22 u3; let u27 := R.symm 27 0 (r4_2 hr9830 (R.symmF u10) (R.symmF a0) (R.symmF u11) (R.symmF u23) (R.symmF u19)); let u28 := R.symm 27 2 (r4_2 hr9849 (R.symmF u10) (R.symmF a0) (R.symmF u11) (R.symmF u25) (R.symmF u7)); let u29 := of_f (fun u_h => c10181 u25 u_h u24); let u30 := R.transF1 (R.symm 0 27 u27) (R.symmF u8); let u31 := R.transF1 (R.symm 0 27 u27) (R.symmF u1); let u32 := R.transF2 (R.symm 2 27 u28) (R.symmF u6); let u33 := R.transF2 (R.symm 8 11 u29) (R.symmF u0); let u34 := of_f (fun u_h => c10123 u26 u_h u32); let u35 := R.transF1 (R.symm 1 19 u34) (R.symmF u15); let u36 := of_f (fun u_h => c10247 u_h u33 u30 u35 a1); let u37 := R.transF1 (R.symm 5 27 u36) (R.symmF u4); let u38 := of_f (fun u_h => c10193 u_h u37 a2); let u39 := R.transF1 (R.symm 5 27 u36) (R.symmF u14); let u40 := R.transF1 (R.symm 9 20 u38) u5; c10171 u40 u31 u39
  have c10249 : R.eq 8 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9831; let u1 := hm9832; let u2 := hm9834; let u3 := hm9841; let u4 := hm9941; let u5 := hm9959; let u6 := hm9989; let u7 := hm10060; let u8 := hm10063; let u9 := hm10068; let u10 := hm10086; let u11 := of_f (fun u_h => c10248 u_h a0 a1); let u12 := R.transF1 (R.symm 11 27 u11) u10; let u13 := R.transF1 (R.symm 11 27 u11) u2; let u14 := R.transF1 (R.symm 11 27 u11) u4; let u15 := R.transF1 u11 a0; let u16 := of_f (fun u_h => c10197 u12 u_h u13); let u17 := R.transF1 (R.symm 10 16 u16) u8; let u18 := R.transF1 u16 u1; let u19 := of_f (fun u_h => c10147 u18 u_h u15); let u20 := of_f (fun u_h => c10161 u17 u_h u14); let u21 := R.transF1 (R.symm 8 10 u19) u6; let u22 := R.transF1 (R.symm 8 10 u19) (R.symmF u0); let u23 := R.transF1 u20 u12; let u24 := R.transF2 (R.symm 1 27 u20) (R.symmF u9); let u25 := of_f (fun u_h => c10231 u_h u21 u22); let u26 := of_f (fun u_h => c10143 u24 u21 u_h); let u27 := R.transF1 (R.symm 1 9 u25) u23; let u28 := of_f (fun u_h => c10136 u27 u_h u22); R.transC u28 u26 u3
  have c10250 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9831; let u1 := hm9834; let u2 := hm9864; let u3 := hm9897; let u4 := hm9931; let u5 := hm9941; let u6 := hm9945; let u7 := hm9959; let u8 := hm9961; let u9 := hm9969; let u10 := hm9978; let u11 := hm9987; let u12 := hm9989; let u13 := hm10013; let u14 := hm10024; let u15 := hm10039; let u16 := hm10067; let u17 := hm10071; let u18 := of_f (fun u_h => c10249 u_h a0); let u19 := R.transF1 (R.symm 8 27 u18) u13; let u20 := R.transF1 (R.symm 8 27 u18) u3; let u21 := R.transF1 (R.symm 8 27 u18) (R.symmF u0); let u22 := R.transF1 (R.symm 8 27 u18) u9; let u23 := R.transF1 (R.symm 8 27 u18) u12; let u24 := of_f (fun u_h => c10209 u_h u19 a0); let u25 := of_f (fun u_h => c10152 u_h u20 u22); let u26 := of_f (fun u_h => c10193 u_h u21 a0); let u27 := of_f (fun u_h => c10131 u_h u23 u21); let u28 := R.transF1 (R.symm 6 20 u24) (R.symmF u2); let u29 := R.transF2 (R.symm 6 20 u24) (R.symmF u17); let u30 := R.transF2 (R.symm 6 20 u24) (R.symmF u10); let u31 := R.transF2 (R.symm 2 19 u25) (R.symmF u6); let u32 := R.transF2 (R.symm 9 20 u26) (R.symmF u28); let u33 := R.transF1 (R.symm 5 19 u27) (R.symmF u15); let u34 := of_f (fun u_h => c10108 u29 u_h u33); let u35 := R.transF1 (R.symm 10 19 u34) u7; let u36 := of_f (fun u_h => c10184 u35 u_h u22); let u37 := R.transF2 (R.symm 0 27 u36) (R.symmF u21); let u38 := of_f (fun u_h => c10136 u37 u_h u32); let u39 := R.transF1 (R.symm 4 10 u38) u8; hr9833 u2 u30 (R.symmF u31) u1 (R.symmF u39) (R.symmF u5)
  exact let u0 := hm9835; let u1 := hm9846; let u2 := hm9851; let u3 := hm9852; let u4 := hm9859; let u5 := hm9861; let u6 := hm9895; let u7 := hm9901; let u8 := hm9959; let u9 := hm9961; let u10 := hm9969; let u11 := hm9987; let u12 := hm10057; let u13 := hm10063; let u14 := hm10064; let u15 := hm10074; let u16 := hm10078; let u17 := hm10086; let u18 := of_f (fun u_h => c10250 u_h); let u19 := R.transF1 (R.symm 14 27 u18) u4; let u20 := R.transF1 (R.symm 14 27 u18) u6; let u21 := R.transF2 (R.symm 14 27 u18) (R.symmF u16); let u22 := R.transF1 (R.symm 14 27 u18) u0; let u23 := R.transF2 (R.symm 14 27 u18) (R.symmF u14); let u24 := R.transF1 (R.symm 14 27 u18) u15; let u25 := of_f (fun u_h => c10237 u19 u_h u20); let u26 := R.transF1 (R.symm 10 19 u25) u8; let u27 := R.transF1 u25 u7; let u28 := R.transF1 u25 u11; let u29 := of_f (fun u_h => c10184 u26 u_h u24); let u30 := of_f (fun u_h => c10117 u27 u_h u21); let u31 := of_f (fun u_h => c10095 u28 u_h u21); let u32 := R.trans 0 27 14 u29 (R.symm 14 27 u18); let u33 := R.transF1 (R.symm 0 27 u29) (R.symmF u17); let u34 := R.transF2 (R.symm 0 27 u29) (R.symmF u22); let u35 := R.transF1 (R.symm 7 15 u30) u3; let u36 := R.transF1 (R.symm 7 15 u30) (R.symmF u10); let u37 := R.transF1 u31 u35; let u38 := R.transF1 (R.symm 0 14 u32) (R.symmF u1); let u39 := of_f (fun u_h => c10178 u20 u_h u33); let u40 := of_f (fun u_h => c10136 u34 u_h u28); let u41 := of_f (fun u_h => c10185 u37 u_h u38); let u42 := R.transF1 u39 u36; let u43 := R.transF1 (R.symm 4 10 u40) u9; let u44 := R.transF1 (R.symm 2 14 u41) u5; let u45 := of_f (fun u_h => c10147 u43 u_h u42); let u46 := of_f (fun u_h => c10183 u44 u_h u23); R.transC u45 u46 u2

theorem bad24_126 : ¬ PathGood 2 4 (codeToTourney 8 2305) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 2305 c
  have hm9834 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9904 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm10012 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9859 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9970 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm10044 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9890 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm10021 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9870 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9926 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm10037 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm10040 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm10060 : R.eq 0 11 = false := hm2_of hnomono 0 1 5 rfl
  have hm9837 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9907 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm9861 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9959 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm9915 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9916 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9968 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10046 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9846 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9998 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm9952 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10041 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10051 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9863 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9877 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm10034 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9892 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9991 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm9932 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9950 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm9960 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm9992 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm9999 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9961 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9853 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm9855 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm9919 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9944 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm10014 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10047 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hr9885 : R.eq 20 12 = false → R.eq 20 8 = false → R.eq 20 9 = false → R.eq 12 8 = false → R.eq 12 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 6 5 2 4 3 rfl
  have hr9898 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 7 6 3 2 4 rfl
  have hr9910 : R.eq 11 12 = false → R.eq 11 8 = false → R.eq 11 9 = false → R.eq 12 8 = false → R.eq 12 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 1 5 2 4 3 rfl
  have hr9924 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 3 = false → R.eq 8 9 = false → R.eq 8 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 5 2 4 3 0 rfl
  have hr9933 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 11 = false → R.eq 17 2 = false → R.eq 17 11 = false → R.eq 2 11 = false → False := hr4_of hnorain 7 6 2 1 5 rfl
  have hr9934 : R.eq 6 0 = false → R.eq 6 11 = false → R.eq 6 12 = false → R.eq 0 11 = false → R.eq 0 12 = false → R.eq 11 12 = false → False := hr4_of hnorain 4 0 1 5 2 rfl
  have hr9949 : R.eq 2 11 = false → R.eq 2 14 = false → R.eq 2 9 = false → R.eq 11 14 = false → R.eq 11 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 1 5 4 3 rfl
  have hr9965 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 7 6 2 0 1 rfl
  have hr9971 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 4 = false → R.eq 19 9 = false → R.eq 19 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 7 6 4 3 1 rfl
  have hr9979 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr9982 : R.eq 18 4 = false → R.eq 18 11 = false → R.eq 18 12 = false → R.eq 4 11 = false → R.eq 4 12 = false → R.eq 11 12 = false → False := hr4_of hnorain 6 3 1 5 2 rfl
  have hr10005 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr10011 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10020 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 7 6 5 4 0 rfl
  have hr10026 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have hr10036 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 11 = false → R.eq 19 7 = false → R.eq 19 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 7 6 4 1 5 rfl
  have hr10045 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 7 6 4 0 1 rfl
  have hr9958 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr9884 : R.eq 0 11 = false → R.eq 0 12 = false → R.eq 0 8 = false → R.eq 11 12 = false → R.eq 11 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 0 1 5 2 4 rfl
  have hr9847 : R.eq 7 11 = false → R.eq 7 13 = false → R.eq 7 3 = false → R.eq 11 13 = false → R.eq 11 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 1 5 3 0 rfl
  have hr9831 : R.eq 9 4 = false → R.eq 9 11 = false → R.eq 9 12 = false → R.eq 4 11 = false → R.eq 4 12 = false → R.eq 11 12 = false → False := hr4_of hnorain 4 3 1 5 2 rfl
  have c10072 : R.eq 8 20 = false → R.eq 9 12 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9904; let u2 := hm10012; hr9885 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10079 : R.eq 5 27 = false → R.eq 8 18 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9970; let u2 := hm10044; hr9898 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10086 : R.eq 8 11 = false → R.eq 9 11 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9890; let u2 := hm10012; hr9910 u1 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u0
  have c10094 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm10012; let u2 := hm10021; hr9924 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10098 : R.eq 2 27 = false → R.eq 11 17 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9870; let u1 := hm9926; let u2 := hm10037; hr9933 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10099 : R.eq 0 12 = false → R.eq 6 11 = false → R.eq 6 12 = false → False := fun a0 a1 a2 => let u0 := hm9890; let u1 := hm10040; let u2 := hm10060; hr9934 (R.symmF u1) a1 a2 u2 a0 u0
  have c10108 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9907; let u2 := hm9926; hr9949 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c10117 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9861; let u1 := hm9959; let u2 := hm10037; hr9965 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10121 : R.eq 4 19 = false → R.eq 4 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9915; let u1 := hm9916; let u2 := hm9968; hr9971 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10126 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm10044; let u2 := hm10046; hr9979 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10129 : R.eq 4 12 = false → R.eq 11 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9890; let u2 := hm9998; hr9982 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c10145 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9952; let u2 := hm10041; hr10005 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10151 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9952; let u1 := hm10041; let u2 := hm10051; hr10011 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10158 : R.eq 6 20 = false → R.eq 6 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9952; let u2 := hm10041; hr10020 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10161 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9877; let u2 := hm10034; hr10026 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10169 : R.eq 7 27 = false → R.eq 11 19 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9892; let u1 := hm9916; let u2 := hm9991; hr10036 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10174 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9916; let u1 := hm9932; let u2 := hm10040; hr10045 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10189 : R.eq 9 12 = false → R.eq 9 27 = true → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9877; let u2 := hm9904; let u3 := hm9950; let u4 := hm9952; let u5 := hm9960; let u6 := hm9970; let u7 := hm9991; let u8 := hm9992; let u9 := hm9999; let u10 := hm10012; let u11 := hm10021; let u12 := hm10040; let u13 := hm10041; let u14 := hm10044; let u15 := hm10051; let u16 := hm10060; let u17 := R.transF1 (R.symm 9 27 a1) u1; let u18 := R.transF1 (R.symm 9 27 a1) (R.symmF a0); let u19 := R.transF2 (R.symm 9 27 a1) (R.symmF u4); let u20 := R.transF1 (R.symm 9 27 a1) u0; let u21 := of_f (fun u_h => c10072 u_h a0 u19); let u22 := of_f (fun u_h => c10079 u17 u_h u20); let u23 := R.transF1 (R.symm 8 20 u21) u8; let u24 := R.transF1 (R.symm 8 20 u21) u3; let u25 := R.transF1 u22 u9; let u26 := of_f (fun u_h => c10094 u25 u_h a0); let u27 := R.transF1 (R.symm 3 12 u26) u5; let u28 := of_f (fun u_h => c10158 u23 u_h a2); let u29 := of_f (fun u_h => c10151 u24 u_h a2); let u30 := R.trans 6 27 7 u28 (R.symm 7 27 u29); let u31 := R.transF2 (R.symm 6 27 u28) (R.symmF u18); let u32 := R.transF2 (R.symm 6 7 u30) u7; c10099 u27 u32 u31
  have c10190 : R.eq 9 27 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9877; let u1 := hm9915; let u2 := hm9926; let u3 := hm9961; let u4 := hm9998; let u5 := hm10044; let u6 := hm10046; let u7 := of_f (fun u_h => c10189 u_h a0 a1); let u8 := R.transF1 u7 u3; let u9 := R.transF1 (R.symm 9 27 a0) u8; let u10 := R.transF2 (R.symm 9 27 a0) (R.symmF u5); let u11 := R.transF1 (R.symm 9 27 a0) u0; let u12 := R.transF1 (R.symm 9 12 u7) u1; let u13 := of_f (fun u_h => c10126 u_h u9 u11); let u14 := R.transF2 u7 u10; let u15 := R.transF1 (R.symm 2 18 u13) (R.symmF u2); c10129 u12 u15 u14
  have c10191 : R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9834; let u1 := hm9853; let u2 := hm9855; let u3 := hm9877; let u4 := hm9890; let u5 := hm9904; let u6 := hm9919; let u7 := hm9944; let u8 := hm9950; let u9 := hm9960; let u10 := hm9968; let u11 := hm9970; let u12 := hm9991; let u13 := hm10012; let u14 := hm10014; let u15 := hm10021; let u16 := hm10037; let u17 := hm10041; let u18 := hm10047; let u19 := hm10060; let u20 := of_f (fun u_h => c10145 u_h a0 a1); let u21 := R.transF2 (R.symm 9 20 u20) (R.symmF u5); let u22 := R.transF1 (R.symm 9 20 u20) u0; let u23 := R.transF1 (R.symm 9 20 u20) u3; let u24 := R.symm 13 8 (r4_4 hr9958 (R.symmF u18) (R.symmF u23) (R.symmF u22) (R.symmF u14) u11); let u25 := R.transF1 u24 u6; let u26 := R.transF1 (R.symm 8 13 u24) u8; let u27 := R.transF2 (R.symm 8 13 u24) (R.symmF u1); let u28 := of_f (fun u_h => c10094 u25 u_h u21); let u29 := of_f (fun u_h => c10086 u27 u_h u21); let u30 := R.transF1 (R.symm 3 12 u28) u9; let u31 := R.transF1 u28 u7; let u32 := R.transF2 (R.symm 3 12 u28) (R.symmF u4); let u33 := R.transF2 u29 a0; let u34 := R.transF2 u29 u10; let u35 := r4_2 hr9884 u19 u30 u4 (R.symmF u27) (R.symmF u13); let u36 := R.symm 7 3 (r4_2 hr9847 u12 u26 u1 (R.symmF u32) (R.symmF u6)); let u37 := of_f (fun u_h => c10169 u_h u34 u33); let u38 := R.transF2 (R.symm 0 8 u35) (R.symmF u8); let u39 := R.transF2 (R.symm 0 8 u35) u2; let u40 := R.transF1 (R.symm 3 7 u36) u31; let u41 := R.transF1 (R.symm 7 27 u37) u38; let u42 := R.transF1 (R.symm 7 27 u37) u40; c10117 u39 u41 u42
  have c10192 : R.eq 14 27 = false → False := fun a0 => let u0 := of_t (fun u_h => c10190 u_h a0); c10191 u0 a0
  have c10320 : R.eq 9 12 = false → False := fun a0 => let u0 := hm9837; let u1 := hm9855; let u2 := hm9890; let u3 := hm9907; let u4 := hm9915; let u5 := hm9961; let u6 := hm9968; let u7 := hm9998; let u8 := hm10012; let u9 := hm10037; let u10 := hm10051; let u11 := of_f (fun u_h => c10192 u_h); let u12 := R.transF1 (R.symm 14 27 u11) u0; let u13 := R.transF1 (R.symm 14 27 u11) u10; let u14 := R.transF1 (R.symm 14 27 u11) u3; let u15 := of_f (fun u_h => c10169 u13 u_h u14); let u16 := R.transF1 u15 u6; let u17 := R.transF1 (R.symm 11 19 u15) u7; let u18 := of_f (fun u_h => c10121 u17 u_h u12); let u19 := r4_4 hr9831 (R.symmF u4) u16 a0 u7 u2; let u20 := of_f (fun u_h => c10086 u_h u16 a0); let u21 := R.trans 12 4 27 (R.symm 4 12 u19) u18; let u22 := R.transF2 u20 u1; let u23 := R.transF1 (R.symm 12 27 u21) u5; c10098 u23 u22 u14
  exact let u0 := hm9863; let u1 := hm9907; let u2 := hm9944; let u3 := hm9959; let u4 := hm9961; let u5 := hm9968; let u6 := hm10034; let u7 := hm10046; let u8 := hm10051; let u9 := hm10060; let u10 := of_f (fun u_h => c10192 u_h); let u11 := R.transF1 (R.symm 14 27 u10) u0; let u12 := R.transF1 (R.symm 14 27 u10) u8; let u13 := R.transF1 (R.symm 14 27 u10) u1; let u14 := of_f (fun u_h => c10169 u12 u_h u13); let u15 := R.transF1 (R.symm 11 19 u14) u9; let u16 := R.transF1 u14 u5; let u17 := of_f (fun u_h => c10174 u15 u_h u11); let u18 := R.transF1 (R.symm 0 27 u17) (R.symmF u3); let u19 := R.transF1 u10 u18; let u20 := of_f (fun u_h => c10320 u_h); let u21 := R.transF1 u20 u2; let u22 := R.transF1 u20 u4; let u23 := of_f (fun u_h => c10161 u21 u19 u_h); let u24 := of_f (fun u_h => c10108 u22 u_h u16); R.transC u24 (R.symm 5 14 u23) u7

theorem bad24_127 : ¬ PathGood 2 4 (codeToTourney 8 2306) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 2306 c
  have hm9834 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9863 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm9934 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9891 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm9972 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9974 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm9867 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9987 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm10068 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9871 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9919 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm9944 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm9935 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9985 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9915 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9975 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10019 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9839 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9968 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10065 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9880 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10058 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm10029 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9904 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm10009 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm9969 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9850 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9858 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9872 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm9889 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm10016 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm10043 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm10080 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm9937 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm10012 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10033 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10071 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9908 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm9946 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm10010 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm10015 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm10075 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr9898 : R.eq 17 8 = false → R.eq 17 9 = false → R.eq 17 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 2 4 3 1 rfl
  have hr9906 : R.eq 16 0 = false → R.eq 16 1 = false → R.eq 16 8 = false → R.eq 0 1 = false → R.eq 0 8 = false → R.eq 1 8 = false → False := hr4_of hnorain 6 1 0 2 4 rfl
  have hr9910 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 7 6 3 2 4 rfl
  have hr9931 : R.eq 16 11 = false → R.eq 16 14 = false → R.eq 16 6 = false → R.eq 11 14 = false → R.eq 11 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 6 1 5 4 0 rfl
  have hr9986 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 4 = false → R.eq 19 9 = false → R.eq 19 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 7 6 4 3 1 rfl
  have hr10001 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr10022 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr10035 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr10045 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 5 2 4 3 1 rfl
  have hr10056 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 11 = false → R.eq 19 7 = false → R.eq 19 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 7 6 4 1 5 rfl
  have hr10069 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 1 = false → R.eq 16 0 = false → R.eq 16 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 7 6 1 0 2 rfl
  have hr9953 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 1 = false → R.eq 18 3 = false → R.eq 18 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 7 6 3 0 2 rfl
  have hr9973 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr9922 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 1 = false → R.eq 13 3 = false → R.eq 13 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 6 5 3 0 2 rfl
  have c10105 : R.eq 4 8 = false → R.eq 4 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9863; let u2 := hm9934; hr9898 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10109 : R.eq 0 8 = false → R.eq 1 16 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm9891; let u1 := hm9972; let u2 := hm9974; hr9906 (R.symmF u1) (R.symmF a1) (R.symmF a2) u2 a0 u0
  have c10112 : R.eq 5 27 = false → R.eq 8 18 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9987; let u2 := hm10068; hr9910 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10128 : R.eq 6 11 = false → R.eq 6 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm9871; let u1 := hm9919; let u2 := hm9944; hr9931 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10164 : R.eq 4 19 = false → R.eq 4 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9934; let u1 := hm9935; let u2 := hm9985; hr9986 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10175 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9915; let u1 := hm9975; let u2 := hm10019; hr10001 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10189 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9839; let u1 := hm9968; let u2 := hm10065; hr10022 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10200 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm10019; let u2 := hm10058; hr10035 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10207 : R.eq 4 8 = false → R.eq 4 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9934; let u2 := hm10029; hr10045 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c10217 : R.eq 7 27 = false → R.eq 11 19 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9904; let u1 := hm9935; let u2 := hm10009; hr10056 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10225 : R.eq 0 27 = false → R.eq 1 16 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9969; let u1 := hm9972; let u2 := hm9974; hr10069 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10240 : R.eq 9 27 = true → False := fun a0 => let u0 := hm9834; let u1 := hm9850; let u2 := hm9858; let u3 := hm9872; let u4 := hm9889; let u5 := hm9891; let u6 := hm9934; let u7 := hm9974; let u8 := hm9987; let u9 := hm10016; let u10 := hm10043; let u11 := hm10058; let u12 := hm10068; let u13 := hm10080; let u14 := R.transF1 (R.symm 9 27 a0) u10; let u15 := R.transF2 (R.symm 9 27 a0) (R.symmF u11); let u16 := R.transF1 (R.symm 9 27 a0) u0; let u17 := R.transF1 (R.symm 9 27 a0) u4; let u18 := of_f (fun u_h => c10112 u17 u_h u16); let u19 := R.transF1 (R.symm 8 18 u18) u5; let u20 := R.transF1 u18 u1; let u21 := R.symm 27 1 (r4_2 hr9953 (R.symmF u12) (R.symmF u14) (R.symmF u9) (R.symmF u19) (R.symmF u13)); let u22 := R.transF1 (R.symm 1 27 u21) (R.symmF u3); let u23 := of_f (fun u_h => c10105 u20 u_h u15); let u24 := R.transF1 (R.symm 1 27 u21) u7; let u25 := of_f (fun u_h => c10200 u_h u24 u22); R.transC u25 (R.symm 4 17 u23) u2
  have c10241 : R.eq 9 20 = true → False := fun a0 => let u0 := hm9834; let u1 := hm9858; let u2 := hm9872; let u3 := hm9889; let u4 := hm9891; let u5 := hm9915; let u6 := hm9937; let u7 := hm9974; let u8 := hm9987; let u9 := hm10012; let u10 := hm10019; let u11 := hm10033; let u12 := hm10043; let u13 := hm10071; let u14 := hm10080; let u15 := R.transF1 (R.symm 9 20 a0) u12; let u16 := R.transF2 (R.symm 9 20 a0) (R.symmF u5); let u17 := R.transF1 (R.symm 9 20 a0) u0; let u18 := R.transF1 (R.symm 9 20 a0) u3; let u19 := R.symm 13 8 (r4_4 hr9973 (R.symmF u13) (R.symmF u18) (R.symmF u17) (R.symmF u11) u8); let u20 := R.transF1 (R.symm 8 13 u19) u4; let u21 := R.transF1 u19 u9; let u22 := R.symm 20 1 (r4_2 hr9922 (R.symmF u13) (R.symmF u15) (R.symmF u6) (R.symmF u20) (R.symmF u14)); let u23 := of_f (fun u_h => c10207 u21 u_h u16); let u24 := R.transF1 (R.symm 1 20 u22) u7; let u25 := R.transF1 (R.symm 1 20 u22) (R.symmF u2); let u26 := R.transF1 (R.symm 4 12 u23) u1; c10175 u26 u24 u25
  exact let u0 := hm9858; let u1 := hm9863; let u2 := hm9872; let u3 := hm9908; let u4 := hm9919; let u5 := hm9944; let u6 := hm9946; let u7 := hm9969; let u8 := hm9972; let u9 := hm9974; let u10 := hm10010; let u11 := hm10015; let u12 := hm10058; let u13 := hm10065; let u14 := hm10075; let u15 := of_t (fun u_h => c10240 u_h); let u16 := of_t (fun u_h => c10241 u_h); let u17 := of_f (fun u_h => c10189 u16 u15 u_h); let u18 := R.transF2 (R.symm 14 27 u17) (R.symmF u7); let u19 := R.transF1 (R.symm 14 27 u17) u14; let u20 := R.transF1 (R.symm 14 27 u17) u4; let u21 := of_f (fun u_h => c10217 u19 u_h u20); let u22 := R.transF1 u21 u6; let u23 := R.transF1 (R.symm 11 19 u21) u11; let u24 := of_f (fun u_h => c10128 u22 u_h u18); let u25 := of_f (fun u_h => c10164 u23 u_h u15); let u26 := R.transF1 (R.symm 6 16 u24) u3; let u27 := R.transF1 (R.symm 6 16 u24) (R.symmF u10); let u28 := R.transF1 (R.symm 4 27 u25) u0; let u29 := of_f (fun u_h => c10109 u_h u26 u27); let u30 := of_f (fun u_h => c10225 u28 u26 u_h); let u31 := R.transF2 (R.symm 0 8 u29) u1; let u32 := R.transF1 (R.symm 1 27 u30) (R.symmF u2); c10200 u31 u28 u32

theorem bad24_128 : ¬ PathGood 2 4 (codeToTourney 8 4101) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 4101 c
  have hm9848 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm10018 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10028 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm9835 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9918 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm9852 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9963 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9845 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9882 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9898 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9831 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9840 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm9992 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9850 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9888 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm9849 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9930 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm10005 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9924 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10023 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9899 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9865 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm9915 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm10014 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9926 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm9861 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9977 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm9880 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm9897 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9904 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm9914 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9928 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9932 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm9969 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm9866 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9931 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm9968 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9980 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10002 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9910 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9997 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm10012 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm10026 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr9859 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 12 = false → R.eq 18 5 = false → R.eq 18 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 7 6 3 2 5 rfl
  have hr9884 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 7 6 3 1 2 rfl
  have hr9891 : R.eq 13 4 = false → R.eq 13 2 = false → R.eq 13 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 5 3 1 2 0 rfl
  have hr9917 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 7 6 4 1 2 rfl
  have hr9933 : R.eq 12 14 = false → R.eq 12 9 = false → R.eq 12 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 2 5 4 3 0 rfl
  have hr9937 : R.eq 17 12 = false → R.eq 17 14 = false → R.eq 17 6 = false → R.eq 12 14 = false → R.eq 12 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 6 2 5 4 0 rfl
  have hr9941 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 7 6 2 0 1 rfl
  have hr9949 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 6 5 3 1 rfl
  have hr9957 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 3 = false → R.eq 20 13 = false → R.eq 20 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 7 6 5 3 0 rfl
  have hr9958 : R.eq 5 12 = false → R.eq 5 10 = false → R.eq 5 0 = false → R.eq 12 10 = false → R.eq 12 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 3 2 5 0 1 rfl
  have hr9970 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9983 : R.eq 17 12 = false → R.eq 17 13 = false → R.eq 17 3 = false → R.eq 12 13 = false → R.eq 12 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 6 2 5 3 0 rfl
  have hr10024 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 7 6 4 2 5 rfl
  have hr9837 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 11 = false → R.eq 5 12 = false → R.eq 5 11 = false → R.eq 12 11 = false → False := hr4_of hnorain 6 3 2 5 1 rfl
  have hr9833 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 5 = false → R.eq 20 13 = false → R.eq 20 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 7 6 5 3 2 rfl
  have c10038 : R.eq 5 27 = false → R.eq 12 18 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm10018; let u2 := hm10028; hr9859 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10047 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9918; let u2 := hm10018; hr9884 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10050 : R.eq 1 4 = false → R.eq 1 13 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm9852; let u1 := hm9918; let u2 := hm9963; hr9891 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10064 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm9882; let u2 := hm9898; hr9917 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10071 : R.eq 3 12 = false → R.eq 3 14 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9840; let u2 := hm9992; hr9933 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10075 : R.eq 6 12 = false → R.eq 6 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm9850; let u2 := hm9888; hr9937 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c10079 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9849; let u1 := hm9930; let u2 := hm10005; hr9941 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10086 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9924; let u1 := hm9963; let u2 := hm10023; hr9949 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10093 : R.eq 3 20 = false → R.eq 3 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9899; let u1 := hm9924; let u2 := hm10023; hr9957 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10094 : R.eq 0 5 = false → R.eq 0 12 = false → R.eq 5 10 = false → False := fun a0 a1 a2 => let u0 := hm9865; let u1 := hm9915; let u2 := hm10028; hr9958 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c10100 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9924; let u2 := hm10014; hr9970 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10111 : R.eq 3 12 = false → R.eq 3 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm9888; let u1 := hm9899; let u2 := hm9926; hr9983 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u1)
  have c10140 : R.eq 8 27 = false → R.eq 12 19 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9861; let u1 := hm9898; let u2 := hm9977; hr10024 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10150 : R.eq 3 20 = true → R.eq 5 20 = true → R.eq 9 18 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm9848; let u2 := hm9880; let u3 := hm9897; let u4 := hm9904; let u5 := hm9914; let u6 := hm9918; let u7 := hm9924; let u8 := hm9928; let u9 := hm9932; let u10 := hm9969; let u11 := hm9992; let u12 := hm10014; let u13 := hm10018; let u14 := hm10028; let u15 := R.transF1 (R.symm 3 20 a0) (R.symmF u11); let u16 := R.transF1 (R.symm 3 20 a0) u9; let u17 := R.transF2 (R.symm 3 20 a0) (R.symmF u12); let u18 := R.trans 3 20 5 a0 (R.symm 5 20 a1); let u19 := R.transF2 (R.symm 3 5 u18) u14; let u20 := R.transF2 (R.symm 5 20 a1) u7; let u21 := R.transF2 (R.symm 5 20 a1) (R.symmF u5); let u22 := R.transF2 (R.symm 5 20 a1) (R.symmF u8); let u23 := R.transF1 a1 u16; let u24 := of_f (fun u_h => c10071 u19 u17 u_h); let u25 := of_f (fun u_h => c10094 u23 u_h u21); let u26 := R.transF2 u24 a2; let u27 := of_f (fun u_h => c10038 u20 u26 u_h); let u28 := R.transF1 (R.symm 12 27 u27) (R.symmF u0); let u29 := of_f (fun u_h => c10100 u15 u_h u28); let u30 := R.transF1 (R.symm 9 27 u29) u3; let u31 := R.symm 18 11 (r4_2 hr9837 (R.symmF u1) (R.symmF u26) u14 u22 (R.symmF u2)); let u32 := R.trans 0 12 27 u25 u27; let u33 := R.transF1 (R.symm 0 27 u32) (R.symmF u10); let u34 := of_f (fun u_h => c10047 u_h u33 u30); R.transC u34 (R.symm 11 18 u31) u4
  have c10151 : R.eq 5 20 = true → R.eq 9 27 = true → R.eq 14 27 = false → False := fun a0 a1 _ => let u0 := hm9852; let u1 := hm9866; let u2 := hm9897; let u3 := hm9918; let u4 := hm9926; let u5 := hm9931; let u6 := hm9932; let u7 := hm9968; let u8 := hm9969; let u9 := hm9992; let u10 := hm10005; let u11 := hm10018; let u12 := hm10023; let u13 := hm10028; let u14 := R.transF1 (R.symm 9 27 a1) u2; let u15 := R.transF1 (R.symm 9 27 a1) u1; let u16 := R.transF1 (R.symm 9 27 a1) u9; let u17 := R.transF2 (R.symm 9 27 a1) (R.symmF u11); let u18 := of_t (fun u_h => c10150 u_h a0 u17); let u19 := of_f (fun u_h => c10093 u18 u16 u_h); let u20 := R.transF1 (R.symm 13 27 u19) u4; let u21 := R.transF2 (R.symm 13 27 u19) (R.symmF u10); let u22 := of_f (fun u_h => c10038 u15 u_h u20); let u23 := R.transF1 u22 u7; let u24 := R.transF1 (R.symm 12 18 u22) u5; let u25 := of_f (fun u_h => c10111 u23 u_h u21); let u26 := of_f (fun u_h => c10047 u24 u_h u14); let u27 := R.transF1 (R.symm 3 17 u25) u6; let u28 := R.transF1 (R.symm 2 27 u26) u8; let u29 := R.transF1 (R.symm 2 27 u26) u0; c10079 u27 u28 u29
  have c10152 : R.eq 9 27 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9852; let u1 := hm9866; let u2 := hm9897; let u3 := hm9918; let u4 := hm9924; let u5 := hm9926; let u6 := hm9931; let u7 := hm9932; let u8 := hm9968; let u9 := hm9969; let u10 := hm9980; let u11 := hm10005; let u12 := hm10018; let u13 := hm10023; let u14 := hm10028; let u15 := of_t (fun u_h => c10151 u_h a0 a1); let u16 := R.transF1 (R.symm 9 27 a0) u2; let u17 := R.transF1 (R.symm 9 27 a0) u1; let u18 := R.symm 27 13 (r4_1 hr9833 (R.symmF u4) (R.symmF u17) (R.symmF u13) (R.symmF u15) (R.symmF u10)); let u19 := R.transF1 (R.symm 13 27 u18) u5; let u20 := R.transF2 (R.symm 13 27 u18) (R.symmF u11); let u21 := of_f (fun u_h => c10038 u17 u_h u19); let u22 := R.transF1 u21 u8; let u23 := R.transF1 (R.symm 12 18 u21) u6; let u24 := of_f (fun u_h => c10111 u22 u_h u20); let u25 := of_f (fun u_h => c10047 u23 u_h u16); let u26 := R.transF1 (R.symm 3 17 u24) u7; let u27 := R.transF1 (R.symm 2 27 u25) u9; let u28 := R.transF1 (R.symm 2 27 u25) u0; c10079 u26 u27 u28
  have c10153 : R.eq 13 27 = true → R.eq 3 12 = false → R.eq 9 27 = false → False := fun a0 a1 _ => let u0 := hm9852; let u1 := hm9918; let u2 := hm9926; let u3 := hm9931; let u4 := hm9932; let u5 := hm9963; let u6 := hm9969; let u7 := hm9980; let u8 := hm10005; let u9 := hm10018; let u10 := hm10028; let u11 := R.transF1 (R.symm 13 27 a0) u2; let u12 := R.transF1 (R.symm 13 27 a0) u7; let u13 := of_f (fun u_h => c10038 u12 u_h u11); let u14 := R.transF1 (R.symm 13 27 a0) u5; let u15 := R.transF2 (R.symm 13 27 a0) (R.symmF u8); let u16 := of_f (fun u_h => c10111 a1 u_h u15); let u17 := R.transF1 (R.symm 12 18 u13) u3; let u18 := R.transF1 (R.symm 3 17 u16) u4; let u19 := of_f (fun u_h => c10047 u17 u_h u14); let u20 := R.transF1 (R.symm 2 27 u19) u6; let u21 := R.transF1 (R.symm 2 27 u19) u0; c10079 u18 u20 u21
  have c10154 : R.eq 3 12 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9849; let u1 := hm9866; let u2 := hm9897; let u3 := hm9918; let u4 := hm9924; let u5 := hm9932; let u6 := hm9963; let u7 := hm9969; let u8 := hm9980; let u9 := hm9992; let u10 := hm10002; let u11 := hm10005; let u12 := hm10014; let u13 := hm10023; let u14 := of_t (fun u_h => c10152 u_h a1); let u15 := of_f (fun u_h => c10100 u_h u14 a1); let u16 := R.transF1 (R.symm 9 20 u15) u9; let u17 := R.transF1 (R.symm 9 20 u15) u1; let u18 := of_t (fun u_h => c10153 u_h a0 u14); let u19 := of_f (fun u_h => c10093 u16 u_h u18); let u20 := R.symm 27 5 (r4_2 hr9833 (R.symmF u4) (R.symmF u18) (R.symmF u13) (R.symmF u17) (R.symmF u8)); let u21 := R.transF1 (R.symm 9 20 u15) u2; let u22 := R.transF1 (R.symm 3 27 u19) u5; let u23 := R.transF2 (R.symm 3 27 u19) (R.symmF u11); let u24 := R.transF1 (R.symm 5 27 u20) u10; let u25 := of_f (fun u_h => c10079 u_h u22 u24); let u26 := of_f (fun u_h => c10086 u21 u_h u18); let u27 := of_f (fun u_h => c10111 a0 u23 u_h); let u28 := R.transF1 (R.symm 0 17 u25) (R.symmF u7); let u29 := R.transF1 u26 u24; let u30 := R.transF1 u27 u0; let u31 := R.transF1 u27 u28; c10050 u29 u30 u31
  have c10155 : R.eq 13 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9866; let u1 := hm9924; let u2 := hm9980; let u3 := hm9992; let u4 := hm10014; let u5 := hm10023; let u6 := hm10028; let u7 := of_f (fun u_h => c10154 u_h a1); let u8 := of_t (fun u_h => c10152 u_h a1); let u9 := of_f (fun u_h => c10100 u_h u8 a1); let u10 := R.transF2 (R.symm 3 12 u7) (R.symmF u6); let u11 := R.transF1 (R.symm 9 20 u9) u3; let u12 := R.transF1 (R.symm 9 20 u9) u0; let u13 := of_f (fun u_h => c10093 u11 u_h a0); let u14 := R.symm 27 5 (r4_2 hr9833 (R.symmF u1) (R.symmF a0) (R.symmF u5) (R.symmF u12) (R.symmF u2)); R.transC u13 (R.symm 5 27 u14) u10
  have c10156 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9926; let u1 := hm9968; let u2 := hm9980; let u3 := hm10018; let u4 := hm10028; let u5 := of_f (fun u_h => c10154 u_h a0); let u6 := of_f (fun u_h => c10155 u_h a0); let u7 := R.transF2 u5 u1; let u8 := R.transF1 (R.symm 13 27 u6) u0; let u9 := R.transF1 (R.symm 13 27 u6) u2; c10038 u9 u7 u8
  exact let u0 := hm9840; let u1 := hm9852; let u2 := hm9910; let u3 := hm9931; let u4 := hm9969; let u5 := hm9997; let u6 := hm10005; let u7 := hm10012; let u8 := hm10026; let u9 := of_f (fun u_h => c10156 u_h); let u10 := R.transF2 (R.symm 14 27 u9) (R.symmF u6); let u11 := R.transF1 (R.symm 14 27 u9) u0; let u12 := R.transF1 (R.symm 14 27 u9) u8; let u13 := R.transF1 (R.symm 14 27 u9) u5; let u14 := of_f (fun u_h => c10140 u13 u_h u11); let u15 := R.transF1 u14 u2; let u16 := R.transF1 (R.symm 12 19 u14) u3; let u17 := of_f (fun u_h => c10075 u15 u_h u10); let u18 := of_f (fun u_h => c10064 u16 u_h u12); let u19 := R.transF1 (R.symm 6 17 u17) u7; let u20 := R.transF1 (R.symm 2 27 u18) u4; let u21 := R.transF1 (R.symm 2 27 u18) u1; c10079 u19 u20 u21

theorem bad24_129 : ¬ PathGood 2 4 (codeToTourney 8 4108) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 4108 c
  have hm9856 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm10036 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10044 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm9854 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9876 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm9950 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm9863 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9922 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm9947 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9840 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9937 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm9903 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm9944 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm9984 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9907 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm9927 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9972 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm9949 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm10057 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm10022 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9942 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10038 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9894 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9920 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9970 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9832 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm9943 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9877 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9962 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9833 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9844 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9933 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9975 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm10049 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm9945 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9892 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm9935 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm10001 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm9860 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9919 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm10033 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9846 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm9858 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm10026 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm10042 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hr9868 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 12 = false → R.eq 18 5 = false → R.eq 18 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 7 6 3 2 5 rfl
  have hr9870 : R.eq 7 2 = false → R.eq 7 12 = false → R.eq 7 10 = false → R.eq 2 12 = false → R.eq 2 10 = false → R.eq 12 10 = false → False := hr4_of hnorain 4 1 2 5 0 rfl
  have hr9871 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 1 = false → R.eq 11 2 = false → R.eq 11 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 5 1 2 0 rfl
  have hr9898 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 7 6 3 1 2 rfl
  have hr9924 : R.eq 17 12 = false → R.eq 17 13 = false → R.eq 17 4 = false → R.eq 12 13 = false → R.eq 12 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 6 2 5 3 1 rfl
  have hr9940 : R.eq 19 6 = false → R.eq 19 3 = false → R.eq 19 5 = false → R.eq 6 3 = false → R.eq 6 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 6 4 0 3 2 rfl
  have hr9959 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 3 = false → R.eq 11 0 = false → R.eq 11 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 6 5 1 0 3 rfl
  have hr9964 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 1 = false → R.eq 18 5 = false → R.eq 18 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 7 6 3 2 0 rfl
  have hr9967 : R.eq 27 20 = false → R.eq 27 13 = false → R.eq 27 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 7 6 5 3 1 rfl
  have hr9978 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9982 : R.eq 27 16 = false → R.eq 27 2 = false → R.eq 27 12 = false → R.eq 16 2 = false → R.eq 16 12 = false → R.eq 2 12 = false → False := hr4_of hnorain 7 6 1 2 5 rfl
  have hr10005 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 4 3 2 0 rfl
  have hr10013 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have hr10014 : R.eq 12 13 = false → R.eq 12 4 = false → R.eq 12 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 5 3 1 0 rfl
  have hr10019 : R.eq 27 20 = false → R.eq 27 10 = false → R.eq 27 3 = false → R.eq 20 10 = false → R.eq 20 3 = false → R.eq 10 3 = false → False := hr4_of hnorain 7 6 5 0 3 rfl
  have hr10043 : R.eq 11 2 = false → R.eq 11 1 = false → R.eq 11 3 = false → R.eq 2 1 = false → R.eq 2 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 5 1 2 0 3 rfl
  have hr10046 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 3 = false → R.eq 16 0 = false → R.eq 16 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 7 6 1 0 3 rfl
  have hr9831 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9986 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 5 3 2 0 rfl
  have hr9836 : R.eq 20 10 = false → R.eq 20 3 = false → R.eq 20 5 = false → R.eq 10 3 = false → R.eq 10 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 6 5 0 3 2 rfl
  have hr9830 : R.eq 27 17 = false → R.eq 27 12 = false → R.eq 27 11 = false → R.eq 17 12 = false → R.eq 17 11 = false → R.eq 12 11 = false → False := hr4_of hnorain 7 6 2 5 1 rfl
  have hr9839 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 3 = false → R.eq 17 1 = false → R.eq 17 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 7 6 2 0 3 rfl
  have hr9857 : R.eq 12 11 = false → R.eq 12 0 = false → R.eq 12 3 = false → R.eq 11 0 = false → R.eq 11 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 2 5 1 0 3 rfl
  have c10063 : R.eq 5 27 = false → R.eq 12 18 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9856; let u1 := hm10036; let u2 := hm10044; hr9868 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10065 : R.eq 2 10 = false → R.eq 7 10 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9876; let u2 := hm9950; hr9870 (R.symmF u0) a2 a1 u2 a0 (R.symmF u1)
  have c10066 : R.eq 1 11 = false → R.eq 1 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9922; let u2 := hm9947; hr9871 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10076 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9840; let u1 := hm9937; let u2 := hm10036; hr9898 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10091 : R.eq 4 12 = false → R.eq 4 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm9903; let u1 := hm9944; let u2 := hm9984; hr9924 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u2)
  have c10100 : R.eq 3 19 = false → R.eq 5 6 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9907; let u1 := hm9927; let u2 := hm9972; hr9940 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10111 : R.eq 0 20 = false → R.eq 3 11 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm9947; let u1 := hm9949; let u2 := hm10057; hr9959 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10115 : R.eq 1 18 = false → R.eq 1 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9856; let u1 := hm10022; let u2 := hm10036; hr9964 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10118 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9942; let u1 := hm9984; let u2 := hm10038; hr9967 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10125 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9894; let u1 := hm9920; let u2 := hm9970; hr9978 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10128 : R.eq 2 27 = false → R.eq 12 16 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9943; let u2 := hm9950; hr9982 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10147 : R.eq 1 9 = false → R.eq 1 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9962; let u2 := hm10022; hr10005 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10154 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9877; let u2 := hm10022; hr10013 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10155 : R.eq 0 12 = false → R.eq 0 13 = false → R.eq 4 12 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm9944; let u2 := hm9984; hr10014 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10159 : R.eq 3 20 = false → R.eq 3 27 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9933; let u1 := hm9942; let u2 := hm9975; hr10019 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10173 : R.eq 1 11 = false → R.eq 2 3 = false → R.eq 3 11 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9922; let u2 := hm10049; hr10043 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c10175 : R.eq 0 27 = false → R.eq 3 16 = false → R.eq 3 27 = false → False := fun a0 a1 a2 => let u0 := hm9943; let u1 := hm9945; let u2 := hm9949; hr10046 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10188 : R.eq 3 27 = true → R.eq 13 27 = false → False := fun a0 a1 => let u0 := hm9844; let u1 := hm9892; let u2 := hm9922; let u3 := hm9935; let u4 := hm9937; let u5 := hm9942; let u6 := hm9947; let u7 := hm9949; let u8 := hm9950; let u9 := hm9972; let u10 := hm9984; let u11 := hm10036; let u12 := hm10038; let u13 := hm10044; let u14 := hm10057; let u15 := R.transF1 (R.symm 3 27 a0) u7; let u16 := R.transF2 (R.symm 3 27 a0) (R.symmF u5); let u17 := R.transF1 (R.symm 3 27 a0) (R.symmF u3); let u18 := of_f (fun u_h => c10118 u_h u17 a1); let u19 := R.transF1 (R.symm 4 20 u18) u0; let u20 := R.symm 27 11 (r4_1 hr9831 (R.symmF u5) (R.symmF u15) (R.symmF u6) (R.symmF u19) (R.symmF u14)); let u21 := of_f (fun u_h => c10111 u19 u_h u16); let u22 := R.transF1 (R.symm 11 27 u20) u2; let u23 := R.transF2 (R.symm 3 11 u21) u1; let u24 := of_f (fun u_h => c10076 u_h u22 u17); let u25 := R.transF1 (R.symm 2 18 u24) (R.symmF u8); let u26 := R.transF1 (R.symm 3 27 a0) (R.symmF u9); let u27 := of_f (fun u_h => c10063 u26 u25 u_h); R.transC a0 (R.symm 12 27 u27) u23
  have c10189 : R.eq 3 20 = true → R.eq 13 27 = false → False := fun a0 a1 => let u0 := hm9832; let u1 := hm9844; let u2 := hm9935; let u3 := hm9942; let u4 := hm9947; let u5 := hm9949; let u6 := hm9972; let u7 := hm9984; let u8 := hm10001; let u9 := hm10022; let u10 := hm10038; let u11 := hm10049; let u12 := hm10057; let u13 := R.transF2 (R.symm 3 20 a0) u3; let u14 := R.transF1 (R.symm 3 20 a0) u5; let u15 := R.transF1 (R.symm 3 20 a0) u11; let u16 := R.transF1 (R.symm 3 20 a0) (R.symmF u2); let u17 := of_f (fun u_h => c10118 u16 u_h a1); let u18 := R.transF1 (R.symm 4 27 u17) u1; let u19 := of_f (fun u_h => c10175 u18 u_h u13); let u20 := R.transF2 (R.symm 3 20 a0) (R.symmF u4); let u21 := R.transF1 (R.symm 3 20 a0) (R.symmF u6); let u22 := R.symm 27 11 (r4_1 hr9831 (R.symmF u3) (R.symmF u18) (R.symmF u4) (R.symmF u14) (R.symmF u12)); let u23 := R.transF1 u19 u0; let u24 := of_f (fun u_h => c10173 u_h u23 u20); let u25 := R.symm 13 1 (r4_4 hr9986 (R.symmF u10) (R.symmF u21) (R.symmF u15) (R.symmF u8) (R.symmF u9)); let u26 := R.transF2 (R.symm 11 27 u22) (R.symmF a1); R.transC (R.symm 1 11 u24) u25 u26
  have c10190 : R.eq 4 27 = true → R.eq 13 27 = false → False := fun a0 a1 => let u0 := hm9844; let u1 := hm9876; let u2 := hm9892; let u3 := hm9937; let u4 := hm9945; let u5 := hm10038; let u6 := hm10057; let u7 := of_t (fun u_h => c10188 u_h a1); let u8 := of_t (fun u_h => c10189 u_h a1); let u9 := of_f (fun u_h => c10159 u8 u7 u_h); let u10 := R.transF1 (R.symm 4 27 a0) u0; let u11 := R.transF1 (R.symm 4 27 a0) u3; let u12 := R.trans 4 27 10 a0 (R.symm 10 27 u9); let u13 := R.transF1 (R.symm 10 27 u9) (R.symmF u1); let u14 := of_f (fun u_h => c10175 u10 u_h u7); let u15 := of_f (fun u_h => c10128 u11 u_h u13); let u16 := R.transF2 (R.symm 4 10 u12) u1; let u17 := R.transF1 u15 u4; let u18 := R.trans 3 16 12 u14 (R.symm 12 16 u15); let u19 := of_f (fun u_h => c10155 u17 u_h u16); let u20 := R.transF2 (R.symm 3 12 u18) (R.symmF u2); let u21 := of_f (fun u_h => c10111 u_h u20 u8); R.transC (R.symm 0 13 u19) u21 u5
  have c10191 : R.eq 13 27 = false → False := fun a0 => let u0 := hm9844; let u1 := hm9860; let u2 := hm9919; let u3 := hm9920; let u4 := hm9922; let u5 := hm9933; let u6 := hm9937; let u7 := hm9947; let u8 := hm9972; let u9 := hm9975; let u10 := hm9984; let u11 := hm10022; let u12 := hm10033; let u13 := hm10038; let u14 := hm10049; let u15 := hm10057; let u16 := of_t (fun u_h => c10188 u_h a0); let u17 := of_t (fun u_h => c10189 u_h a0); let u18 := of_t (fun u_h => c10190 u_h a0); let u19 := of_f (fun u_h => c10118 u_h u18 a0); let u20 := of_f (fun u_h => c10159 u17 u16 u_h); let u21 := R.transF1 (R.symm 4 20 u19) u0; let u22 := R.transF1 (R.symm 4 20 u19) u6; let u23 := R.transF1 (R.symm 4 20 u19) (R.symmF u2); let u24 := R.transF2 (R.symm 10 27 u20) (R.symmF u3); let u25 := of_f (fun u_h => c10111 u21 u_h u17); let u26 := R.transF1 (R.symm 3 11 u25) u14; let u27 := of_f (fun u_h => c10066 u26 u_h u22); let u28 := R.transF1 (R.symm 1 20 u27) (R.symmF u11); let u29 := R.symm 10 5 (r4_4 hr9836 (R.symmF u5) (R.symmF u17) (R.symmF u28) (R.symmF u9) u8); let u30 := R.transF2 (R.symm 1 20 u27) (R.symmF u12); let u31 := R.transF2 (R.symm 1 20 u27) (R.symmF u23); let u32 := of_f (fun u_h => c10154 u31 u30 u_h); let u33 := R.transF2 (R.symm 5 10 u29) u24; let u34 := of_f (fun u_h => c10147 u31 u_h u33); let u35 := R.transF2 (R.symm 5 14 u32) (R.symmF u1); let u36 := R.transF1 (R.symm 1 19 u34) (R.symmF u14); c10100 u36 u35 u33
  exact let u0 := hm9840; let u1 := hm9846; let u2 := hm9854; let u3 := hm9858; let u4 := hm9863; let u5 := hm9876; let u6 := hm9892; let u7 := hm9903; let u8 := hm9922; let u9 := hm9933; let u10 := hm9935; let u11 := hm9937; let u12 := hm9942; let u13 := hm9944; let u14 := hm9947; let u15 := hm9949; let u16 := hm9950; let u17 := hm9962; let u18 := hm9970; let u19 := hm9972; let u20 := hm9975; let u21 := hm9984; let u22 := hm10001; let u23 := hm10022; let u24 := hm10026; let u25 := hm10036; let u26 := hm10042; let u27 := hm10044; let u28 := hm10049; let u29 := hm10057; let u30 := of_f (fun u_h => c10191 u_h); let u31 := R.transF2 (R.symm 13 27 u30) (R.symmF u24); let u32 := R.transF1 (R.symm 13 27 u30) u13; let u33 := R.transF1 (R.symm 13 27 u30) u22; let u34 := R.transF1 (R.symm 13 27 u30) u21; let u35 := of_f (fun u_h => c10063 u33 u_h u32); let u36 := R.transF1 (R.symm 12 18 u35) (R.symmF u1); let u37 := R.transF1 (R.symm 12 18 u35) u16; let u38 := R.transF1 u35 u0; let u39 := R.transF1 (R.symm 12 18 u35) u6; let u40 := of_f (fun u_h => c10076 u37 u_h u34); let u41 := of_f (fun u_h => c10091 u38 u_h u31); let u42 := R.transF1 (R.symm 2 27 u40) u4; let u43 := R.transF2 (R.symm 2 27 u40) (R.symmF u12); let u44 := R.transF1 (R.symm 2 27 u40) (R.symmF u2); let u45 := R.transF1 (R.symm 2 27 u40) (R.symmF u8); let u46 := R.transF1 (R.symm 4 17 u41) u10; let u47 := of_f (fun u_h => c10115 u_h u42 u33); let u48 := R.symm 17 11 (r4_4 hr9830 (R.symmF u24) (R.symmF u32) (R.symmF u45) (R.symmF u7) (R.symmF u6)); let u49 := R.symm 27 3 (r4_2 hr9839 (R.symmF u24) (R.symmF u42) (R.symmF u3) (R.symmF u46) u28); let u50 := R.transF2 (R.symm 1 18 u47) (R.symmF u36); let u51 := R.transF2 (R.symm 1 18 u47) (R.symmF u39); let u52 := R.trans 1 18 12 u47 (R.symm 12 18 u35); let u53 := R.transF1 u48 u46; let u54 := R.transF1 (R.symm 3 27 u49) u15; let u55 := R.transF1 (R.symm 3 27 u49) (R.symmF u20); let u56 := R.transF2 (R.symm 3 27 u49) (R.symmF u32); let u57 := R.transF2 (R.symm 3 27 u49) (R.symmF u12); let u58 := of_f (fun u_h => c10066 u51 u_h u43); let u59 := R.symm 12 0 (r4_1 hr9857 (R.symmF u6) (R.symmF u56) (R.symmF u29) (R.symmF u53) u15); let u60 := of_f (fun u_h => c10125 u_h u54 u44); let u61 := R.transF2 (R.symm 2 27 u40) (R.symmF u55); let u62 := R.transF1 (R.symm 1 20 u58) (R.symmF u23); let u63 := R.trans 0 12 1 u59 (R.symm 1 12 u52); let u64 := R.transF1 (R.symm 0 12 u59) (R.symmF u18); let u65 := R.transF2 (R.symm 0 19 u60) (R.symmF u17); let u66 := of_f (fun u_h => c10065 u61 u_h u64); let u67 := R.symm 10 5 (r4_4 hr9836 (R.symmF u9) (R.symmF u57) (R.symmF u62) (R.symmF u20) u19); let u68 := R.transF2 u63 u65; let u69 := R.transF2 u66 u26; let u70 := R.transF2 (R.symm 5 10 u67) u69; c10154 u68 u50 u70

theorem bad24_130 : ¬ PathGood 2 4 (codeToTourney 8 4164) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 4164 c
  have hm9846 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm9994 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm10075 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9860 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9904 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm9907 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm9930 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9956 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm9938 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm9969 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9879 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm10053 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm10074 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm9862 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm9950 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9962 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm9931 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9985 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10002 : R.eq 5 24 = false := R.symmF (hm2_of hnomono 7 3 2 rfl)
  have hm9853 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9972 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm9912 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm10057 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9901 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9845 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm10009 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10063 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm10083 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9964 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9832 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm9963 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9966 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm10065 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10006 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm10025 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm9991 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9899 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm9917 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm9934 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm10070 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm9951 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9833 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9844 : R.eq 3 24 = false := R.symmF (hm2_of hnomono 7 3 0 rfl)
  have hm9873 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9876 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm9857 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm10015 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm10068 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10051 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hm9880 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9967 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm10048 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9858 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm10029 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10077 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hr9852 : R.eq 12 14 = false → R.eq 12 7 = false → R.eq 12 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 2 5 4 1 0 rfl
  have hr10054 : R.eq 9 4 = false → R.eq 9 2 = false → R.eq 9 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 4 3 1 2 0 rfl
  have hr9939 : R.eq 6 9 = false → R.eq 6 4 = false → R.eq 6 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 0 4 3 1 2 rfl
  have hr9866 : R.eq 11 2 = false → R.eq 11 1 = false → R.eq 11 6 = false → R.eq 2 1 = false → R.eq 2 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 5 1 2 0 4 rfl
  have hr9870 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 1 = false → R.eq 11 2 = false → R.eq 11 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 5 1 2 0 rfl
  have hr9903 : R.eq 25 9 = false → R.eq 25 5 = false → R.eq 25 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 7 4 3 2 0 rfl
  have hr9914 : R.eq 20 10 = false → R.eq 20 6 = false → R.eq 20 7 = false → R.eq 10 6 = false → R.eq 10 7 = false → R.eq 6 7 = false → False := hr4_of hnorain 6 5 0 4 1 rfl
  have hr9928 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 7 6 4 3 2 rfl
  have hr9929 : R.eq 24 5 = false → R.eq 24 1 = false → R.eq 24 6 = false → R.eq 5 1 = false → R.eq 5 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 7 3 2 0 4 rfl
  have hr9936 : R.eq 6 7 = false → R.eq 6 2 = false → R.eq 6 12 = false → R.eq 7 2 = false → R.eq 7 12 = false → R.eq 2 12 = false → False := hr4_of hnorain 0 4 1 2 5 rfl
  have hr9948 : R.eq 10 6 = false → R.eq 10 7 = false → R.eq 10 2 = false → R.eq 6 7 = false → R.eq 6 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 5 0 4 1 2 rfl
  have hr9949 : R.eq 27 17 = false → R.eq 27 12 = false → R.eq 27 14 = false → R.eq 17 12 = false → R.eq 17 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 7 6 2 5 4 rfl
  have hr9955 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 7 6 4 1 2 rfl
  have hr9975 : R.eq 13 4 = false → R.eq 13 0 = false → R.eq 13 6 = false → R.eq 4 0 = false → R.eq 4 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 5 3 1 0 4 rfl
  have hr9979 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 6 = false → R.eq 11 0 = false → R.eq 11 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 6 5 1 0 4 rfl
  have hr9984 : R.eq 27 20 = false → R.eq 27 10 = false → R.eq 27 6 = false → R.eq 20 10 = false → R.eq 20 6 = false → R.eq 10 6 = false → False := hr4_of hnorain 7 6 5 0 4 rfl
  have hr10007 : R.eq 27 16 = false → R.eq 27 2 = false → R.eq 27 12 = false → R.eq 16 2 = false → R.eq 16 12 = false → R.eq 2 12 = false → False := hr4_of hnorain 7 6 1 2 5 rfl
  have hr10014 : R.eq 27 17 = false → R.eq 27 12 = false → R.eq 27 13 = false → R.eq 17 12 = false → R.eq 17 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 7 6 2 5 3 rfl
  have hr10018 : R.eq 17 12 = false → R.eq 17 14 = false → R.eq 17 7 = false → R.eq 12 14 = false → R.eq 12 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 6 2 5 4 1 rfl
  have hr10024 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10043 : R.eq 0 6 = false → R.eq 0 8 = false → R.eq 0 12 = false → R.eq 6 8 = false → R.eq 6 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 1 0 4 2 5 rfl
  have hr10046 : R.eq 24 4 = false → R.eq 24 0 = false → R.eq 24 6 = false → R.eq 4 0 = false → R.eq 4 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 7 3 1 0 4 rfl
  have hr10049 : R.eq 24 4 = false → R.eq 24 2 = false → R.eq 24 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 7 3 1 2 0 rfl
  have hr10050 : R.eq 17 12 = false → R.eq 17 11 = false → R.eq 17 0 = false → R.eq 12 11 = false → R.eq 12 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 6 2 5 1 0 rfl
  have hr10055 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 6 = false → R.eq 13 3 = false → R.eq 13 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 6 5 3 0 4 rfl
  have hr10059 : R.eq 25 8 = false → R.eq 25 12 = false → R.eq 25 11 = false → R.eq 8 12 = false → R.eq 8 11 = false → R.eq 12 11 = false → False := hr4_of hnorain 7 4 2 5 1 rfl
  have hr10064 : R.eq 17 12 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 12 14 = false → R.eq 12 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 6 2 5 4 3 rfl
  have hr10071 : R.eq 24 3 = false → R.eq 24 6 = false → R.eq 24 8 = false → R.eq 3 6 = false → R.eq 3 8 = false → R.eq 6 8 = false → False := hr4_of hnorain 7 3 0 4 2 rfl
  have hr10072 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 7 6 4 2 5 rfl
  have hr9831 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9850 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 2 = false → R.eq 20 11 = false → R.eq 20 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 7 6 5 1 2 rfl
  have hr9861 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 6 = false → R.eq 18 3 = false → R.eq 18 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 7 6 3 0 4 rfl
  have hr9893 : R.eq 8 12 = false → R.eq 8 11 = false → R.eq 8 0 = false → R.eq 12 11 = false → R.eq 12 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 4 2 5 1 0 rfl
  have c10085 : R.eq 0 12 = false → R.eq 0 14 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9994; let u2 := hm10075; hr9852 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c10086 : R.eq 1 9 = false → R.eq 2 6 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9904; let u2 := hm9907; let u3 := hm9930; let u4 := hm9956; let u5 := R.symm 4 1 (r4_4 hr10054 (R.symmF u3) (R.symmF a2) (R.symmF a0) (R.symmF u4) (R.symmF u0)); let u6 := R.transF2 u5 u2; hr9939 u1 (R.symmF u6) (R.symmF a1) (R.symmF u3) (R.symmF a2) (R.symmF u4)
  have c10087 : R.eq 1 11 = false → R.eq 2 6 = false → R.eq 6 11 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9907; let u2 := hm9938; hr9866 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c10091 : R.eq 1 11 = false → R.eq 1 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9938; let u2 := hm9969; hr9870 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10105 : R.eq 1 9 = false → R.eq 1 25 = false → R.eq 5 25 = false → False := fun a0 a1 a2 => let u0 := hm9879; let u1 := hm10053; let u2 := hm10074; hr9903 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10111 : R.eq 6 20 = false → R.eq 7 10 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9950; let u2 := hm9962; hr9914 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10122 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9879; let u1 := hm9931; let u2 := hm9985; hr9928 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10123 : R.eq 1 24 = false → R.eq 5 6 = false → R.eq 6 24 = false → False := fun a0 a1 a2 => let u0 := hm9907; let u1 := hm10002; let u2 := hm10053; hr9929 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) a1 u0
  have c10127 : R.eq 2 6 = false → R.eq 6 12 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9962; let u2 := hm9972; hr9936 u1 (R.symmF a0) a1 (R.symmF u0) a2 u2
  have c10135 : R.eq 2 6 = false → R.eq 2 10 = false → R.eq 7 10 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9862; let u2 := hm9962; hr9948 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u0)
  have c10136 : R.eq 12 27 = false → R.eq 14 17 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9912; let u2 := hm10057; hr9949 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10140 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9901; let u2 := hm9931; hr9955 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10152 : R.eq 0 13 = false → R.eq 4 6 = false → R.eq 6 13 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm10009; let u2 := hm10063; hr9975 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c10156 : R.eq 0 20 = false → R.eq 6 11 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm9969; let u1 := hm10063; let u2 := hm10083; hr9979 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10161 : R.eq 6 20 = false → R.eq 6 27 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9950; let u2 := hm9964; hr9984 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10179 : R.eq 2 27 = false → R.eq 12 16 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9963; let u2 := hm9972; hr10007 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10183 : R.eq 12 27 = false → R.eq 13 17 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9912; let u1 := hm9966; let u2 := hm10057; hr10014 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10186 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9912; let u2 := hm10075; hr10018 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10192 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9964; let u1 := hm10065; let u2 := hm10075; hr10024 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10207 : R.eq 0 8 = false → R.eq 0 12 = false → R.eq 6 12 = false → False := fun a0 a1 a2 => let u0 := hm10006; let u1 := hm10025; let u2 := hm10063; hr10043 u2 a0 a1 u0 a2 u1
  have c10210 : R.eq 0 24 = false → R.eq 4 6 = false → R.eq 6 24 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm9991; let u2 := hm10063; hr10046 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c10212 : R.eq 1 4 = false → R.eq 1 24 = false → R.eq 2 24 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9956; let u2 := hm9991; hr10049 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10213 : R.eq 0 12 = false → R.eq 0 17 = false → R.eq 11 17 = false → False := fun a0 a1 a2 => let u0 := hm9899; let u1 := hm9912; let u2 := hm10083; hr10050 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10215 : R.eq 1 4 = false → R.eq 1 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9930; let u2 := hm9956; hr10054 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10216 : R.eq 3 20 = false → R.eq 6 13 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm9917; let u1 := hm9934; let u2 := hm10070; hr10055 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10219 : R.eq 8 11 = false → R.eq 11 25 = false → R.eq 12 25 = false → False := fun a0 a1 a2 => let u0 := hm9899; let u1 := hm9951; let u2 := hm10025; hr10059 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u0)
  have c10222 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9846; let u2 := hm9912; hr10064 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10225 : R.eq 3 8 = false → R.eq 6 24 = false → R.eq 8 24 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm9917; let u2 := hm10006; hr10071 (R.symmF u0) (R.symmF a1) (R.symmF a2) u1 a0 u2
  have c10226 : R.eq 8 27 = false → R.eq 12 19 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9873; let u1 := hm9931; let u2 := hm10025; hr10072 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10236 : R.eq 7 27 = true → R.eq 11 27 = false → False := fun a0 a1 => let u0 := hm9853; let u1 := hm9876; let u2 := hm9938; let u3 := hm9950; let u4 := hm9962; let u5 := hm9964; let u6 := hm9969; let u7 := hm9972; let u8 := hm9994; let u9 := hm10063; let u10 := hm10065; let u11 := hm10075; let u12 := hm10083; let u13 := R.transF1 (R.symm 7 27 a0) u8; let u14 := R.symm 20 0 (r4_4 hr9831 (R.symmF u5) (R.symmF a1) (R.symmF u13) (R.symmF u6) (R.symmF u12)); let u15 := R.transF1 (R.symm 0 20 u14) (R.symmF u8); let u16 := R.transF1 (R.symm 7 27 a0) u0; let u17 := R.symm 20 2 (r4_4 hr9850 (R.symmF u5) (R.symmF a1) (R.symmF u16) (R.symmF u6) (R.symmF u2)); let u18 := R.transF2 (R.symm 0 20 u14) (R.symmF u10); let u19 := R.transF1 (R.symm 0 20 u14) (R.symmF u9); let u20 := of_f (fun u_h => c10111 u19 u_h u15); let u21 := R.trans 0 20 2 u14 (R.symm 2 20 u17); let u22 := R.transF2 (R.symm 0 2 u21) u7; let u23 := R.transF2 (R.symm 7 10 u20) u1; c10085 u22 u18 u23
  have c10237 : R.eq 24 27 = true → R.eq 1 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm9857; let u2 := hm9917; let u3 := hm10002; let u4 := hm10015; let u5 := hm10053; let u6 := hm10068; let u7 := R.transF1 a0 a1; let u8 := R.transF1 (R.symm 24 27 a0) u0; let u9 := R.transF1 a0 a2; let u10 := of_f (fun u_h => c10123 u7 u_h u9); let u11 := R.symm 18 6 (r4_4 hr9861 (R.symmF u6) (R.symmF u8) (R.symmF a2) (R.symmF u4) u2); R.transC u10 u11 u1
  have c10238 : R.eq 6 24 = false → R.eq 0 24 = false → R.eq 6 20 = false → R.eq 8 24 = false → R.eq 8 20 = false → False := fun a0 a1 a2 a3 a4 => let u0 := hm10009; let u1 := hm10063; let u2 := hm10070; let u3 := of_f (fun u_h => c10225 u_h a0 a3); let u4 := of_f (fun u_h => c10210 a1 u_h a0); let u5 := R.transF2 (R.symm 3 8 u3) a4; let u6 := R.transF2 u4 u0; c10216 u5 u6 a2
  have c10239 : R.eq 11 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9853; let u1 := hm9860; let u2 := hm9899; let u3 := hm9901; let u4 := hm9907; let u5 := hm9930; let u6 := hm9938; let u7 := hm9950; let u8 := hm9962; let u9 := hm9964; let u10 := hm9969; let u11 := hm9972; let u12 := hm9994; let u13 := hm10002; let u14 := hm10006; let u15 := hm10025; let u16 := hm10051; let u17 := hm10053; let u18 := hm10063; let u19 := hm10065; let u20 := hm10074; let u21 := hm10075; let u22 := hm10083; let u23 := of_t (fun u_h => c10236 u_h a0); let u24 := of_f (fun u_h => c10192 u_h u23 a1); let u25 := R.transF1 (R.symm 7 20 u24) u12; let u26 := R.transF2 u24 u16; let u27 := R.transF1 (R.symm 7 20 u24) u8; let u28 := R.transF2 (R.symm 7 20 u24) (R.symmF u7); let u29 := R.transF1 (R.symm 7 20 u24) u0; let u30 := R.symm 27 0 (r4_2 hr9831 (R.symmF u9) (R.symmF a0) (R.symmF u10) (R.symmF u25) (R.symmF u22)); let u31 := of_f (fun u_h => c10156 u25 u_h u27); let u32 := R.transF1 (R.symm 6 11 u31) (R.symmF u14); let u33 := R.symm 27 2 (r4_2 hr9850 (R.symmF u9) (R.symmF a0) (R.symmF u10) (R.symmF u29) (R.symmF u6)); let u34 := R.transF1 (R.symm 0 27 u30) (R.symmF u18); let u35 := R.trans 0 27 2 u30 (R.symm 2 27 u33); let u36 := R.transF1 (R.symm 6 11 u31) u4; let u37 := R.transF1 u31 u6; let u38 := R.transF2 (R.symm 6 11 u31) u2; let u39 := R.transF1 (R.symm 2 27 u33) u1; let u40 := R.transF1 (R.symm 2 27 u33) (R.symmF u11); let u41 := of_f (fun u_h => c10161 u27 u34 u_h); let u42 := R.transF2 (R.symm 0 2 u35) u11; let u43 := R.symm 8 0 (r4_2 hr9893 u15 u32 (R.symmF u2) (R.symmF u42) (R.symmF u22)); let u44 := of_f (fun u_h => c10091 u36 u_h u29); let u45 := of_f (fun u_h => c10135 u37 u_h u28); let u46 := of_f (fun u_h => c10127 u37 u38 u_h); let u47 := R.transF2 u46 u3; let u48 := of_f (fun u_h => c10226 u_h u47 u40); let u49 := of_t (fun u_h => c10237 u_h u39 u34); let u50 := R.transF2 (R.symm 10 27 u41) (R.symmF u49); let u51 := R.transF2 u43 u25; let u52 := R.transF2 (R.symm 1 20 u44) u26; let u53 := R.transF2 (R.symm 2 10 u45) u50; let u54 := R.transF2 u46 u16; let u55 := R.transF2 (R.symm 8 27 u48) (R.symmF u49); let u56 := R.transF2 (R.symm 0 27 u30) (R.symmF u49); let u57 := of_f (fun u_h => c10219 u32 u_h u54); let u58 := of_f (fun u_h => c10238 u_h u56 u27 u55 u51); let u59 := R.trans 6 11 25 u31 u57; let u60 := R.transF1 (R.symm 6 24 u58) u4; let u61 := R.transF1 u58 u13; let u62 := R.transF1 (R.symm 6 25 u59) u61; let u63 := of_f (fun u_h => c10212 u_h u60 u53); let u64 := of_f (fun u_h => c10105 u_h u52 u62); R.transC (R.symm 1 4 u63) u64 u5
  have c10240 : R.eq 0 8 = false → R.eq 0 12 = false → False := fun a0 a1 => let u0 := hm9880; let u1 := hm9899; let u2 := hm9907; let u3 := hm9938; let u4 := hm9972; let u5 := hm10006; let u6 := hm10025; let u7 := hm10063; let u8 := hm10083; let u9 := r4_1 hr9893 u6 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u8); let u10 := of_f (fun u_h => c10207 a0 a1 u_h); let u11 := R.transF1 (R.symm 8 11 u9) u0; let u12 := R.transF1 (R.symm 8 11 u9) u5; let u13 := R.transF1 u10 u4; c10087 u11 u13 u12
  have c10241 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9899; let u1 := hm9938; let u2 := hm9967; let u3 := hm10048; let u4 := hm10057; let u5 := hm10083; let u6 := of_f (fun u_h => c10239 u_h a0); let u7 := R.transF1 (R.symm 11 27 u6) u1; let u8 := R.transF2 (R.symm 11 27 u6) (R.symmF u4); let u9 := R.transF1 (R.symm 11 27 u6) (R.symmF u0); let u10 := of_f (fun u_h => c10179 u7 u_h u9); let u11 := of_f (fun u_h => c10136 u9 u_h a0); let u12 := R.transF1 u10 u2; let u13 := R.transF1 (R.symm 14 17 u11) u3; let u14 := of_f (fun u_h => c10240 u_h u12); let u15 := of_f (fun u_h => c10213 u12 u_h u8); R.transC (R.symm 0 8 u14) u15 u13
  exact let u0 := hm9833; let u1 := hm9846; let u2 := hm9858; let u3 := hm9901; let u4 := hm9904; let u5 := hm9907; let u6 := hm9931; let u7 := hm9972; let u8 := hm9985; let u9 := hm9994; let u10 := hm10009; let u11 := hm10029; let u12 := hm10048; let u13 := hm10057; let u14 := hm10063; let u15 := hm10075; let u16 := hm10077; let u17 := of_f (fun u_h => c10241 u_h); let u18 := R.transF1 (R.symm 14 27 u17) u0; let u19 := R.transF2 (R.symm 14 27 u17) (R.symmF u13); let u20 := R.transF1 (R.symm 14 27 u17) u1; let u21 := R.transF1 (R.symm 14 27 u17) u12; let u22 := R.transF1 (R.symm 14 27 u17) u15; let u23 := of_f (fun u_h => c10226 u21 u_h u20); let u24 := R.transF1 u23 u8; let u25 := R.transF1 (R.symm 12 19 u23) u7; let u26 := R.transF1 u23 u3; let u27 := R.transF1 (R.symm 12 19 u23) u16; let u28 := of_f (fun u_h => c10222 u24 u_h u19); let u29 := of_f (fun u_h => c10140 u25 u_h u22); let u30 := of_f (fun u_h => c10186 u26 u_h u19); let u31 := of_f (fun u_h => c10122 u27 u_h u18); let u32 := R.transF1 u28 u2; let u33 := R.transF2 (R.symm 2 27 u29) (R.symmF u18); let u34 := R.transF1 (R.symm 7 17 u30) u9; let u35 := R.trans 2 27 5 u29 (R.symm 5 27 u31); let u36 := R.transF1 (R.symm 5 27 u31) (R.symmF u11); let u37 := of_f (fun u_h => c10215 u_h u32 u33); let u38 := of_f (fun u_h => c10086 u32 u_h u33); let u39 := R.transF2 (R.symm 2 5 u35) u11; let u40 := of_f (fun u_h => c10183 u20 u_h u36); let u41 := R.transF2 u37 u5; let u42 := R.transF2 u38 u39; let u43 := R.transF1 u40 u34; c10152 u43 u41 u42

theorem bad24_131 : ¬ PathGood 2 4 (codeToTourney 8 4226) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 4226 c
  have hm9859 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm9866 : R.eq 7 9 = false := hm2_of hnomono 1 4 3 rfl
  have hm9870 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm10006 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm10040 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9855 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm9867 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9921 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm9839 : R.eq 7 16 = false := R.symmF (hm2_of hnomono 6 1 4 rfl)
  have hm9863 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm10066 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10068 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9835 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9966 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10063 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9883 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10015 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10054 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9906 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm9930 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9939 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9965 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9969 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9972 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm9882 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm10025 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm9843 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9932 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm9887 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9929 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm10014 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm10077 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm9933 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm9971 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10009 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm10029 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm10069 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm10082 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9956 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm9964 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm9990 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10046 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hr9898 : R.eq 1 2 = false → R.eq 1 7 = false → R.eq 1 9 = false → R.eq 2 7 = false → R.eq 2 9 = false → R.eq 7 9 = false → False := hr4_of hnorain 0 2 1 4 3 rfl
  have hr9908 : R.eq 11 7 = false → R.eq 11 9 = false → R.eq 11 3 = false → R.eq 7 9 = false → R.eq 7 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 5 1 4 3 0 rfl
  have hr9979 : R.eq 17 12 = false → R.eq 17 14 = false → R.eq 17 6 = false → R.eq 12 14 = false → R.eq 12 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 6 2 5 4 0 rfl
  have hr9983 : R.eq 16 7 = false → R.eq 16 9 = false → R.eq 16 3 = false → R.eq 7 9 = false → R.eq 7 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 1 4 3 0 rfl
  have hr9998 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr10016 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr10032 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr10047 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 1 = false → R.eq 19 6 = false → R.eq 19 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 7 6 4 0 2 rfl
  have hr10062 : R.eq 17 12 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 12 14 = false → R.eq 12 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 6 2 5 4 3 rfl
  have hr10067 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 1 = false → R.eq 16 0 = false → R.eq 16 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 7 6 1 0 2 rfl
  have hr10071 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 7 6 4 2 5 rfl
  have hr10080 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 7 = false → R.eq 18 4 = false → R.eq 18 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 7 6 3 1 4 rfl
  have hr9842 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 7 = false → R.eq 13 4 = false → R.eq 13 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 6 5 3 1 4 rfl
  have hr9860 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr9914 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 5 1 0 2 rfl
  have hr9952 : R.eq 20 11 = false → R.eq 20 7 = false → R.eq 20 6 = false → R.eq 11 7 = false → R.eq 11 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 6 5 1 4 0 rfl
  have c10098 : R.eq 1 7 = false → R.eq 1 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9859; let u1 := hm9866; let u2 := hm9870; hr9898 u2 a0 a1 u0 a2 u1
  have c10103 : R.eq 3 7 = false → R.eq 3 11 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm9866; let u1 := hm10006; let u2 := hm10040; hr9908 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10145 : R.eq 6 12 = false → R.eq 6 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm9867; let u2 := hm9921; hr9979 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c10149 : R.eq 3 7 = false → R.eq 3 16 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm9839; let u1 := hm9866; let u2 := hm10040; hr9983 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u2)
  have c10161 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm10066; let u2 := hm10068; hr9998 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10174 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9966; let u2 := hm10063; hr10016 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10188 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9883; let u1 := hm10015; let u2 := hm10054; hr10032 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10199 : R.eq 1 19 = false → R.eq 1 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9906; let u1 := hm9930; let u2 := hm9939; hr10047 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10211 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9855; let u2 := hm9921; hr10062 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10213 : R.eq 0 27 = false → R.eq 1 16 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9965; let u1 := hm9969; let u2 := hm9972; hr10067 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10215 : R.eq 8 27 = false → R.eq 12 19 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9882; let u1 := hm9930; let u2 := hm10025; hr10071 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10220 : R.eq 4 27 = false → R.eq 7 18 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9932; let u2 := hm10066; hr10080 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10227 : R.eq 9 27 = true → False := fun a0 => let u0 := hm9859; let u1 := hm9866; let u2 := hm9870; let u3 := hm9887; let u4 := hm9929; let u5 := hm9965; let u6 := hm10014; let u7 := hm10015; let u8 := hm10040; let u9 := hm10066; let u10 := hm10068; let u11 := hm10077; let u12 := R.transF1 (R.symm 9 27 a0) u4; let u13 := R.transF1 (R.symm 9 27 a0) u1; let u14 := R.transF2 (R.symm 9 27 a0) (R.symmF u5); let u15 := R.transF1 (R.symm 9 27 a0) u3; let u16 := of_f (fun u_h => c10220 u12 u_h u13); let u17 := R.transF1 u16 u6; let u18 := R.transF1 (R.symm 7 18 u16) u0; let u19 := of_f (fun u_h => c10149 u17 u_h u14); let u20 := of_f (fun u_h => c10161 u18 u_h u15); let u21 := R.transF1 (R.symm 2 27 u20) u2; let u22 := R.transF1 (R.symm 3 16 u19) u11; let u23 := R.transF1 (R.symm 2 27 u20) u7; c10213 u23 u22 u21
  have c10228 : R.eq 9 20 = true → False := fun a0 => let u0 := hm9859; let u1 := hm9866; let u2 := hm9870; let u3 := hm9887; let u4 := hm9929; let u5 := hm9932; let u6 := hm9933; let u7 := hm9971; let u8 := hm9972; let u9 := hm10006; let u10 := hm10009; let u11 := hm10015; let u12 := hm10029; let u13 := hm10040; let u14 := hm10068; let u15 := hm10069; let u16 := hm10077; let u17 := hm10082; let u18 := R.transF1 (R.symm 9 20 a0) u3; let u19 := R.transF1 (R.symm 9 20 a0) u4; let u20 := R.transF1 (R.symm 9 20 a0) u1; let u21 := R.transF2 (R.symm 9 20 a0) (R.symmF u7); let u22 := R.symm 13 7 (r4_4 hr9842 (R.symmF u15) (R.symmF u19) (R.symmF u20) (R.symmF u10) u5); let u23 := R.transF1 u22 u6; let u24 := R.transF1 (R.symm 7 13 u22) u0; let u25 := of_f (fun u_h => c10103 u23 u_h u21); let u26 := R.symm 20 2 (r4_2 hr9860 (R.symmF u15) (R.symmF u18) (R.symmF u12) (R.symmF u24) (R.symmF u14)); let u27 := R.transF1 (R.symm 3 11 u25) u16; let u28 := R.transF1 (R.symm 2 20 u26) u11; let u29 := R.transF1 (R.symm 2 20 u26) u2; hr9914 (R.symmF u7) (R.symmF u28) (R.symmF u29) (R.symmF u17) (R.symmF u27) u8
  exact let u0 := hm9855; let u1 := hm9867; let u2 := hm9870; let u3 := hm9883; let u4 := hm9939; let u5 := hm9956; let u6 := hm9964; let u7 := hm9966; let u8 := hm9971; let u9 := hm9972; let u10 := hm9990; let u11 := hm10006; let u12 := hm10046; let u13 := hm10054; let u14 := hm10063; let u15 := hm10082; let u16 := of_t (fun u_h => c10227 u_h); let u17 := of_t (fun u_h => c10228 u_h); let u18 := of_f (fun u_h => c10174 u17 u16 u_h); let u19 := R.transF1 (R.symm 14 27 u18) u1; let u20 := R.transF2 (R.symm 14 27 u18) (R.symmF u13); let u21 := R.transF1 (R.symm 14 27 u18) u0; let u22 := R.transF1 (R.symm 14 27 u18) u12; let u23 := of_f (fun u_h => c10215 u22 u_h u21); let u24 := R.transF1 (R.symm 12 19 u23) u5; let u25 := R.transF1 u23 u4; let u26 := R.transF1 u23 u10; let u27 := of_f (fun u_h => c10199 u24 u_h u19); let u28 := of_f (fun u_h => c10145 u25 u_h u20); let u29 := of_f (fun u_h => c10211 u26 u_h u20); let u30 := R.transF1 (R.symm 1 27 u27) u9; let u31 := R.transF1 (R.symm 1 27 u27) (R.symmF u2); let u32 := R.transF2 (R.symm 1 27 u27) (R.symmF u7); let u33 := R.transF2 (R.symm 1 27 u27) (R.symmF u16); let u34 := R.trans 6 17 9 u28 (R.symm 9 17 u29); let u35 := R.transF1 u29 u3; let u36 := of_f (fun u_h => c10188 u_h u30 u31); let u37 := of_f (fun u_h => c10098 u_h u33 u35); let u38 := R.transF2 (R.symm 6 9 u34) u17; let u39 := R.trans 0 17 6 u36 (R.symm 6 17 u28); let u40 := R.transF2 u37 u32; let u41 := R.symm 11 6 (r4_4 hr9952 (R.symmF u8) (R.symmF u40) (R.symmF u38) (R.symmF u11) (R.symmF u6)); R.transC u39 u41 u15

theorem bad24_132 : ¬ PathGood 2 4 (codeToTourney 8 556) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 556 c
  have hm9832 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm9937 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm10013 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm9849 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm9866 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm9962 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9838 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9875 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9956 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9831 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm9851 : R.eq 9 18 = false := R.symmF (hm2_of hnomono 6 3 4 rfl)
  have hm10011 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9844 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9885 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9912 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9900 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm9917 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9867 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9996 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm10024 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm9853 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9883 : R.eq 13 26 = false := R.symmF (hm2_of hnomono 7 5 3 rfl)
  have hm9985 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm9926 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm9896 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9931 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9945 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm9991 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm9936 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10009 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10016 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm10018 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9862 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9913 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm9940 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9863 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9848 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9934 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm9943 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10004 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm10030 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9876 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9837 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9929 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm9972 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm9850 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hr9857 : R.eq 27 16 = false → R.eq 27 2 = false → R.eq 27 5 = false → R.eq 16 2 = false → R.eq 16 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 7 6 1 2 3 rfl
  have hr9879 : R.eq 5 9 = false → R.eq 5 7 = false → R.eq 5 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 2 3 4 1 0 rfl
  have hr9888 : R.eq 8 5 = false → R.eq 8 4 = false → R.eq 8 0 = false → R.eq 5 4 = false → R.eq 5 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 2 3 1 0 rfl
  have hr9893 : R.eq 27 18 = false → R.eq 27 9 = false → R.eq 27 8 = false → R.eq 18 9 = false → R.eq 18 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 6 3 4 2 rfl
  have hr9928 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 7 6 4 1 2 rfl
  have hr9932 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 3 = false → R.eq 19 6 = false → R.eq 19 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 7 6 4 0 3 rfl
  have hr9941 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 3 = false → R.eq 8 1 = false → R.eq 8 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 5 4 2 0 3 rfl
  have hr9944 : R.eq 27 16 = false → R.eq 27 2 = false → R.eq 27 1 = false → R.eq 16 2 = false → R.eq 16 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 7 6 1 2 0 rfl
  have hr9950 : R.eq 26 13 = false → R.eq 26 9 = false → R.eq 26 8 = false → R.eq 13 9 = false → R.eq 13 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 7 5 3 4 2 rfl
  have hr9959 : R.eq 8 1 = false → R.eq 8 3 = false → R.eq 8 4 = false → R.eq 1 3 = false → R.eq 1 4 = false → R.eq 3 4 = false → False := hr4_of hnorain 4 2 0 3 1 rfl
  have hr9966 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 3 = false → R.eq 12 1 = false → R.eq 12 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 6 5 2 0 3 rfl
  have hr9967 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9968 : R.eq 0 3 = false → R.eq 0 9 = false → R.eq 0 8 = false → R.eq 3 9 = false → R.eq 3 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 1 0 3 4 2 rfl
  have hr9982 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr9987 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 5 2 3 1 rfl
  have hr9988 : R.eq 26 11 = false → R.eq 26 2 = false → R.eq 26 1 = false → R.eq 11 2 = false → R.eq 11 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 7 5 1 2 0 rfl
  have hr10020 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 3 = false → R.eq 16 0 = false → R.eq 16 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 7 6 1 0 3 rfl
  have hr10029 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 3 = false → R.eq 8 1 = false → R.eq 8 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 6 4 2 0 3 rfl
  have hr9830 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9842 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 2 = false → R.eq 20 11 = false → R.eq 20 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 7 6 5 1 2 rfl
  have hr9836 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 3 = false → R.eq 17 1 = false → R.eq 17 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 7 6 2 0 3 rfl
  have hr9833 : R.eq 17 5 = false → R.eq 17 4 = false → R.eq 17 0 = false → R.eq 5 4 = false → R.eq 5 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 2 3 1 0 rfl
  have hr9914 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 6 5 4 2 rfl
  have hr9843 : R.eq 11 0 = false → R.eq 11 3 = false → R.eq 11 9 = false → R.eq 0 3 = false → R.eq 0 9 = false → R.eq 3 9 = false → False := hr4_of hnorain 5 1 0 3 4 rfl
  have c10034 : R.eq 2 27 = false → R.eq 5 16 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9937; let u2 := hm10013; hr9857 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10043 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm9849; let u1 := hm9866; let u2 := hm9962; hr9879 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10047 : R.eq 0 5 = false → R.eq 0 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm9838; let u1 := hm9875; let u2 := hm9956; hr9888 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10051 : R.eq 8 18 = false → R.eq 8 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9851; let u2 := hm10011; hr9893 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10073 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm9885; let u2 := hm9912; hr9928 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10075 : R.eq 3 19 = false → R.eq 3 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9900; let u1 := hm9912; let u2 := hm9917; hr9932 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10079 : R.eq 1 14 = false → R.eq 3 8 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9996; let u2 := hm10024; hr9941 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10081 : R.eq 1 16 = false → R.eq 1 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9853; let u2 := hm9937; hr9944 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10085 : R.eq 8 13 = false → R.eq 8 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9883; let u2 := hm9985; hr9950 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10093 : R.eq 1 4 = false → R.eq 3 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9926; let u2 := hm10024; hr9959 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c10096 : R.eq 1 20 = false → R.eq 3 12 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm9896; let u1 := hm9931; let u2 := hm10024; hr9966 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10097 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9885; let u1 := hm9912; let u2 := hm9962; hr9967 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10098 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 3 8 = false → False := fun a0 a1 a2 => let u0 := hm9831; let u1 := hm9945; let u2 := hm9991; hr9968 u1 a1 a0 u2 a2 (R.symmF u0)
  have c10110 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9936; let u1 := hm10009; let u2 := hm10016; hr9982 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10114 : R.eq 4 12 = false → R.eq 4 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm9875; let u1 := hm9896; let u2 := hm10018; hr9987 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10115 : R.eq 1 11 = false → R.eq 1 26 = false → R.eq 2 26 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9862; let u2 := hm9913; hr9988 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10134 : R.eq 0 27 = false → R.eq 3 16 = false → R.eq 3 27 = false → False := fun a0 a1 a2 => let u0 := hm9937; let u1 := hm9940; let u2 := hm9945; hr10020 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10141 : R.eq 1 19 = false → R.eq 3 8 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9867; let u2 := hm10024; hr10029 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10143 : R.eq 7 20 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9838; let u1 := hm9844; let u2 := hm9848; let u3 := hm9853; let u4 := hm9862; let u5 := hm9875; let u6 := hm9913; let u7 := hm9926; let u8 := hm9934; let u9 := hm9936; let u10 := hm9943; let u11 := hm9945; let u12 := hm9962; let u13 := hm10004; let u14 := hm10013; let u15 := hm10024; let u16 := hm10030; let u17 := R.transF1 (R.symm 7 20 a0) u12; let u18 := R.transF1 (R.symm 7 20 a0) u1; let u19 := R.transF1 (R.symm 26 27 a1) u4; let u20 := R.symm 27 0 (r4_2 hr9830 (R.symmF u9) (R.symmF u19) (R.symmF u10) (R.symmF u17) (R.symmF u16)); let u21 := R.symm 27 2 (r4_2 hr9842 (R.symmF u9) (R.symmF u19) (R.symmF u10) (R.symmF u18) (R.symmF u6)); let u22 := R.transF1 (R.symm 0 27 u20) (R.symmF u11); let u23 := R.transF2 (R.symm 0 27 u20) (R.symmF u13); let u24 := R.trans 0 27 2 u20 (R.symm 2 27 u21); let u25 := R.transF1 (R.symm 2 27 u21) u3; let u26 := R.transF2 (R.symm 0 2 u24) u14; let u27 := R.symm 17 3 (r4_4 hr9836 (R.symmF u13) (R.symmF u25) (R.symmF u22) (R.symmF u2) u15); let u28 := R.symm 17 4 (r4_1 hr9833 (R.symmF u8) (R.symmF u23) (R.symmF u5) (R.symmF u26) (R.symmF u0)); R.transC u27 (R.symm 4 17 u28) u7
  have c10144 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9838; let u1 := hm9844; let u2 := hm9853; let u3 := hm9862; let u4 := hm9876; let u5 := hm9913; let u6 := hm9926; let u7 := hm9936; let u8 := hm9943; let u9 := hm9945; let u10 := hm9962; let u11 := hm10009; let u12 := hm10013; let u13 := hm10016; let u14 := hm10018; let u15 := hm10024; let u16 := hm10030; let u17 := of_t (fun u_h => c10143 u_h a0); let u18 := R.transF1 (R.symm 26 27 a0) u4; let u19 := of_f (fun u_h => c10110 u17 u_h u18); let u20 := R.transF1 (R.symm 7 27 u19) u10; let u21 := R.transF1 (R.symm 7 27 u19) u1; let u22 := R.transF1 (R.symm 26 27 a0) u3; let u23 := R.symm 20 0 (r4_4 hr9830 (R.symmF u7) (R.symmF u22) (R.symmF u20) (R.symmF u8) (R.symmF u16)); let u24 := R.symm 20 2 (r4_4 hr9842 (R.symmF u7) (R.symmF u22) (R.symmF u21) (R.symmF u8) (R.symmF u5)); let u25 := R.transF1 (R.symm 0 20 u23) (R.symmF u9); let u26 := R.transF1 (R.symm 0 20 u23) (R.symmF u0); let u27 := R.transF1 (R.symm 2 20 u24) u2; let u28 := R.transF1 (R.symm 2 20 u24) (R.symmF u12); let u29 := of_f (fun u_h => c10096 u27 u_h u25); let u30 := of_f (fun u_h => c10114 u_h u26 u28); R.transC u29 (R.symm 4 12 u30) u6
  have c10145 : R.eq 7 27 = true → R.eq 11 27 = false → False := fun a0 a1 => let u0 := hm9838; let u1 := hm9844; let u2 := hm9853; let u3 := hm9913; let u4 := hm9926; let u5 := hm9936; let u6 := hm9943; let u7 := hm9945; let u8 := hm9962; let u9 := hm10013; let u10 := hm10018; let u11 := hm10024; let u12 := hm10030; let u13 := R.transF1 (R.symm 7 27 a0) u8; let u14 := R.symm 20 0 (r4_4 hr9830 (R.symmF u5) (R.symmF a1) (R.symmF u13) (R.symmF u6) (R.symmF u12)); let u15 := R.transF1 (R.symm 7 27 a0) u1; let u16 := R.symm 20 2 (r4_4 hr9842 (R.symmF u5) (R.symmF a1) (R.symmF u15) (R.symmF u6) (R.symmF u3)); let u17 := R.transF1 (R.symm 0 20 u14) (R.symmF u7); let u18 := R.transF1 (R.symm 0 20 u14) (R.symmF u0); let u19 := R.transF1 (R.symm 2 20 u16) u2; let u20 := R.transF1 (R.symm 2 20 u16) (R.symmF u9); let u21 := of_f (fun u_h => c10114 u_h u18 u20); let u22 := of_f (fun u_h => c10096 u19 u_h u17); R.transC u22 (R.symm 4 12 u21) u4
  have c10146 : R.eq 11 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9838; let u1 := hm9844; let u2 := hm9848; let u3 := hm9853; let u4 := hm9875; let u5 := hm9913; let u6 := hm9926; let u7 := hm9934; let u8 := hm9936; let u9 := hm9943; let u10 := hm9945; let u11 := hm9962; let u12 := hm10004; let u13 := hm10009; let u14 := hm10013; let u15 := hm10016; let u16 := hm10024; let u17 := hm10030; let u18 := of_t (fun u_h => c10145 u_h a0); let u19 := of_f (fun u_h => c10110 u_h u18 a1); let u20 := R.transF1 (R.symm 7 20 u19) u11; let u21 := R.transF1 (R.symm 7 20 u19) u1; let u22 := R.symm 27 0 (r4_2 hr9830 (R.symmF u8) (R.symmF a0) (R.symmF u9) (R.symmF u20) (R.symmF u17)); let u23 := R.symm 27 2 (r4_2 hr9842 (R.symmF u8) (R.symmF a0) (R.symmF u9) (R.symmF u21) (R.symmF u5)); let u24 := R.transF1 (R.symm 0 27 u22) (R.symmF u10); let u25 := R.transF2 (R.symm 0 27 u22) (R.symmF u12); let u26 := R.trans 0 27 2 u22 (R.symm 2 27 u23); let u27 := R.transF2 (R.symm 0 2 u26) u14; let u28 := R.transF1 (R.symm 2 27 u23) u3; let u29 := R.symm 17 4 (r4_1 hr9833 (R.symmF u7) (R.symmF u25) (R.symmF u4) (R.symmF u27) (R.symmF u0)); let u30 := R.symm 17 3 (r4_4 hr9836 (R.symmF u12) (R.symmF u28) (R.symmF u24) (R.symmF u2) u16); R.transC u30 (R.symm 4 17 u29) u6
  have c10147 : R.eq 7 27 = false → R.eq 11 27 = true → False := fun a0 a1 => let u0 := hm9853; let u1 := hm9863; let u2 := hm9913; let u3 := hm9926; let u4 := hm9945; let u5 := hm9956; let u6 := hm10013; let u7 := hm10030; let u8 := R.transF1 (R.symm 11 27 a1) u7; let u9 := R.transF1 (R.symm 11 27 a1) u2; let u10 := of_f (fun u_h => c10097 u_h u8 a0); let u11 := R.transF2 (R.symm 0 19 u10) (R.symmF u1); let u12 := of_f (fun u_h => c10073 u_h u9 a0); let u13 := R.transF1 (R.symm 0 19 u10) (R.symmF u4); let u14 := R.trans 0 19 2 u10 (R.symm 2 19 u12); let u15 := R.transF1 (R.symm 2 19 u12) u0; let u16 := R.transF2 (R.symm 0 2 u14) u6; let u17 := of_f (fun u_h => c10047 u16 u11 u_h); let u18 := R.transF1 (R.symm 4 8 u17) u3; c10141 u15 u18 u13
  have c10148 : R.eq 0 5 = true → R.eq 11 27 = true → False := fun a0 a1 => let u0 := hm9913; let u1 := hm9937; let u2 := hm9940; let u3 := hm10013; let u4 := hm10030; let u5 := R.transF1 (R.symm 11 27 a1) u4; let u6 := R.transF1 (R.symm 11 27 a1) u0; let u7 := R.transF2 a0 u5; let u8 := R.transF2 a0 u2; c10034 u6 u8 u7
  have c10149 : R.eq 0 8 = true → R.eq 3 19 = false → R.eq 11 27 = true → False := fun a0 _ a2 => let u0 := hm9831; let u1 := hm9837; let u2 := hm9849; let u3 := hm9931; let u4 := hm9936; let u5 := hm9945; let u6 := hm9962; let u7 := hm9996; let u8 := hm10009; let u9 := hm10011; let u10 := hm10016; let u11 := hm10018; let u12 := hm10024; let u13 := hm10030; let u14 := R.transF2 (R.symm 0 8 a0) u0; let u15 := R.transF1 (R.symm 11 27 a2) u13; let u16 := of_t (fun u_h => c10148 u_h a2); let u17 := of_f (fun u_h => c10147 u_h a2); let u18 := R.transF1 (R.symm 7 27 u17) (R.symmF u2); let u19 := R.transF1 (R.symm 0 8 a0) (R.symmF u5); let u20 := R.transF2 a0 u15; let u21 := of_f (fun u_h => c10051 u_h u20 u18); let u22 := R.transF1 u21 u1; let u23 := of_f (fun u_h => c10043 u16 u14 u_h); let u24 := R.transF2 (R.symm 7 27 u17) (R.symmF u4); let u25 := R.transF1 (R.symm 7 27 u17) (R.symmF u10); let u26 := R.symm 20 8 (r4_4 hr9914 (R.symmF u4) (R.symmF u25) (R.symmF u20) (R.symmF u8) (R.symmF u7)); let u27 := of_f (fun u_h => c10093 u_h u19 u22); let u28 := R.transF1 (R.symm 8 20 u26) u22; let u29 := R.transF2 (R.symm 5 7 u23) u24; let u30 := R.transF2 u27 u3; c10114 u30 u28 u29
  have c10150 : R.eq 3 19 = false → R.eq 11 27 = true → False := fun a0 a1 => let u0 := hm9837; let u1 := hm9849; let u2 := hm9867; let u3 := hm9913; let u4 := hm9926; let u5 := hm9956; let u6 := hm10011; let u7 := hm10024; let u8 := hm10030; let u9 := R.transF1 (R.symm 11 27 a1) u8; let u10 := of_t (fun u_h => c10148 u_h a1); let u11 := of_f (fun u_h => c10147 u_h a1); let u12 := R.transF1 (R.symm 11 27 a1) u3; let u13 := R.transF1 (R.symm 7 27 u11) (R.symmF u1); let u14 := of_t (fun u_h => c10149 u_h a0 a1); let u15 := of_f (fun u_h => c10047 u10 u14 u_h); let u16 := R.transF1 (R.symm 4 8 u15) u4; let u17 := R.transF2 u15 u0; let u18 := of_f (fun u_h => c10051 u17 u_h u13); let u19 := R.transF1 (R.symm 8 27 u18) u2; let u20 := of_f (fun u_h => c10081 u_h u19 u12); let u21 := R.transF1 (R.symm 1 16 u20) (R.symmF u7); let u22 := of_f (fun u_h => c10134 u9 u21 u_h); R.transC u22 (R.symm 8 27 u18) u16
  have c10151 : R.eq 11 27 = true → False := fun a0 => let u0 := hm9831; let u1 := hm9837; let u2 := hm9849; let u3 := hm9867; let u4 := hm9912; let u5 := hm9913; let u6 := hm9945; let u7 := hm9956; let u8 := hm9991; let u9 := hm10011; let u10 := hm10024; let u11 := hm10030; let u12 := R.transF1 (R.symm 11 27 a0) u11; let u13 := of_f (fun u_h => c10150 u_h a0); let u14 := of_t (fun u_h => c10148 u_h a0); let u15 := of_f (fun u_h => c10147 u_h a0); let u16 := R.transF2 (R.symm 11 27 a0) (R.symmF u4); let u17 := R.transF1 (R.symm 11 27 a0) u5; let u18 := R.transF2 (R.symm 3 19 u13) u4; let u19 := R.trans 7 27 11 u15 (R.symm 11 27 a0); let u20 := R.transF1 (R.symm 7 27 u15) (R.symmF u2); let u21 := R.transF2 (R.symm 3 19 u13) (R.symmF u16); let u22 := of_f (fun u_h => c10134 u12 u_h u18); let u23 := R.transF1 (R.symm 7 11 u19) (R.symmF u2); let u24 := r4_4 hr9843 (R.symmF u11) (R.symmF u21) (R.symmF u23) u6 u8; let u25 := R.transF1 (R.symm 3 16 u22) u10; let u26 := R.transF2 (R.symm 0 9 u24) (R.symmF u0); let u27 := of_f (fun u_h => c10047 u14 u26 u_h); let u28 := R.transF2 u27 u1; let u29 := of_f (fun u_h => c10051 u28 u_h u20); let u30 := of_f (fun u_h => c10081 u25 u_h u17); R.transC u30 (R.symm 8 27 u29) u3
  have c10162 : R.eq 4 8 = true → False := fun a0 => let u0 := hm9837; let u1 := hm9867; let u2 := hm9926; let u3 := hm9929; let u4 := hm9972; let u5 := hm9985; let u6 := hm9991; let u7 := hm9996; let u8 := hm10011; let u9 := hm10024; let u10 := of_t (fun u_h => c10144 u_h); let u11 := of_t (fun u_h => c10151 u_h); let u12 := of_f (fun u_h => c10146 u11 u_h); let u13 := R.transF1 (R.symm 14 27 u12) u7; let u14 := R.transF1 u12 u11; let u15 := R.transF1 (R.symm 4 8 a0) u2; let u16 := R.transF1 (R.symm 4 8 a0) u3; let u17 := R.transF2 a0 u0; let u18 := R.transF2 a0 u4; let u19 := of_f (fun u_h => c10051 u17 u13 u_h); let u20 := R.transF2 (R.symm 9 27 u19) (R.symmF u10); let u21 := R.transF1 (R.symm 9 27 u19) u6; let u22 := of_f (fun u_h => c10085 u18 u_h u20); let u23 := R.transF1 u12 u21; let u24 := R.transF1 (R.symm 8 26 u22) u1; let u25 := R.transF1 (R.symm 8 26 u22) u16; let u26 := of_f (fun u_h => c10079 u_h u15 u23); let u27 := of_f (fun u_h => c10115 u_h u24 u25); R.transC (R.symm 1 11 u27) u26 u14
  have c10163 : R.eq 3 8 = true → False := fun a0 => let u0 := hm9850; let u1 := hm9863; let u2 := hm9996; let u3 := of_t (fun u_h => c10151 u_h); let u4 := of_f (fun u_h => c10146 u3 u_h); let u5 := R.transF1 (R.symm 14 27 u4) u0; let u6 := R.transF1 (R.symm 14 27 u4) u2; let u7 := R.transF2 (R.symm 3 8 a0) u6; let u8 := R.transF2 (R.symm 3 8 a0) u1; c10075 u8 u7 u5
  have c10173 : R.eq 0 8 = false → False := fun a0 => let u0 := hm9866; let u1 := hm9956; let u2 := hm9991; let u3 := of_t (fun u_h => c10162 u_h); let u4 := of_t (fun u_h => c10163 u_h); let u5 := of_f (fun u_h => c10098 a0 u_h u4); let u6 := of_f (fun u_h => c10047 u_h a0 u3); R.transC (R.symm 0 5 u6) u5 u0
  exact let u0 := hm9863; let u1 := hm9996; let u2 := of_t (fun u_h => c10151 u_h); let u3 := of_t (fun u_h => c10145 u_h u2); let u4 := of_f (fun u_h => c10146 u2 u_h); let u5 := R.transF1 (R.symm 14 27 u4) u1; let u6 := of_f (fun u_h => c10173 u_h); let u7 := R.transF2 (R.symm 0 8 u6) u5; let u8 := R.transF2 (R.symm 0 8 u6) u0; c10097 u8 u7 u3

theorem bad24_133 : ¬ PathGood 2 4 (codeToTourney 8 8194) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 8194 c
  have hm9875 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9908 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9917 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9845 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm9916 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm9982 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9851 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm9959 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9979 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm9850 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9869 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm9933 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm9857 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9867 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9886 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9895 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9967 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm9848 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9972 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9974 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9941 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm9868 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9930 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9912 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm9948 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9833 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9970 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9944 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm9839 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9844 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9951 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm9860 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9891 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9914 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9925 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9976 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9885 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9940 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9963 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hr9881 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 2 = false → R.eq 20 12 = false → R.eq 20 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 7 6 5 2 1 rfl
  have hr9889 : R.eq 13 11 = false → R.eq 13 0 = false → R.eq 13 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 3 5 1 0 2 rfl
  have hr9893 : R.eq 9 3 = false → R.eq 9 1 = false → R.eq 9 2 = false → R.eq 3 1 = false → R.eq 3 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 4 3 0 2 1 rfl
  have hr9904 : R.eq 13 14 = false → R.eq 13 6 = false → R.eq 13 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 3 5 4 0 2 rfl
  have hr9906 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 7 6 4 2 1 rfl
  have hr9918 : R.eq 20 10 = false → R.eq 20 1 = false → R.eq 20 2 = false → R.eq 10 1 = false → R.eq 10 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 6 5 0 2 1 rfl
  have hr9929 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr9932 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr9938 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9939 : R.eq 18 13 = false → R.eq 18 12 = false → R.eq 18 2 = false → R.eq 13 12 = false → R.eq 13 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 3 5 2 1 rfl
  have hr9942 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr9950 : R.eq 27 20 = false → R.eq 27 10 = false → R.eq 27 1 = false → R.eq 20 10 = false → R.eq 20 1 = false → R.eq 10 1 = false → False := hr4_of hnorain 7 6 5 0 2 rfl
  have hr9961 : R.eq 13 10 = false → R.eq 13 1 = false → R.eq 13 2 = false → R.eq 10 1 = false → R.eq 10 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 3 5 0 2 1 rfl
  have hr9962 : R.eq 18 4 = false → R.eq 18 0 = false → R.eq 18 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 3 1 0 2 rfl
  have hr9980 : R.eq 9 13 = false → R.eq 9 10 = false → R.eq 9 1 = false → R.eq 13 10 = false → R.eq 13 1 = false → R.eq 10 1 = false → False := hr4_of hnorain 4 3 5 0 2 rfl
  have hr9872 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 5 1 0 2 rfl
  have hr9836 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have hr9852 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 10 = false → R.eq 18 13 = false → R.eq 18 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 7 6 3 5 0 rfl
  have hr9834 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have hr9829 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9888 : R.eq 19 9 = false → R.eq 19 3 = false → R.eq 19 1 = false → R.eq 9 3 = false → R.eq 9 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 6 4 3 0 2 rfl
  have hr9903 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 1 = false → R.eq 18 3 = false → R.eq 18 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 7 6 3 0 2 rfl
  have hr9832 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 1 = false → R.eq 9 3 = false → R.eq 9 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 5 4 3 0 2 rfl
  have c9997 : R.eq 2 20 = false → R.eq 2 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9875; let u1 := hm9908; let u2 := hm9917; hr9881 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10001 : R.eq 0 13 = false → R.eq 1 11 = false → R.eq 1 13 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm9916; let u2 := hm9982; hr9889 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10002 : R.eq 1 9 = false → R.eq 2 3 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9959; let u2 := hm9979; hr9893 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10007 : R.eq 1 13 = false → R.eq 1 14 = false → R.eq 6 13 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9869; let u2 := hm9933; hr9904 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c10009 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9867; let u2 := hm9886; hr9906 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10013 : R.eq 1 20 = false → R.eq 2 10 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9895; let u2 := hm9967; hr9918 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10020 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9972; let u2 := hm9974; hr9929 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10022 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9875; let u1 := hm9917; let u2 := hm9941; hr9932 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10025 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm9886; let u2 := hm9930; hr9938 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10026 : R.eq 2 13 = false → R.eq 2 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm9912; let u1 := hm9917; let u2 := hm9948; hr9939 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10027 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9908; let u2 := hm9970; hr9942 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10033 : R.eq 1 20 = false → R.eq 1 27 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9895; let u1 := hm9908; let u2 := hm9967; hr9950 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10040 : R.eq 1 13 = false → R.eq 2 10 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9944; let u2 := hm9967; hr9961 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10041 : R.eq 0 18 = false → R.eq 1 4 = false → R.eq 1 18 = false → False := fun a0 a1 a2 => let u0 := hm9839; let u1 := hm9844; let u2 := hm9916; hr9962 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10047 : R.eq 1 9 = false → R.eq 1 13 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm9944; let u1 := hm9951; let u2 := hm9967; hr9980 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10054 : R.eq 2 20 = true → False := fun a0 => let u0 := hm9833; let u1 := hm9845; let u2 := hm9851; let u3 := hm9860; let u4 := hm9886; let u5 := hm9891; let u6 := hm9895; let u7 := hm9908; let u8 := hm9914; let u9 := hm9916; let u10 := hm9925; let u11 := hm9933; let u12 := hm9941; let u13 := hm9948; let u14 := hm9951; let u15 := hm9967; let u16 := hm9970; let u17 := hm9972; let u18 := hm9974; let u19 := hm9976; let u20 := hm9982; let u21 := R.transF1 (R.symm 2 20 a0) u12; let u22 := R.transF1 (R.symm 2 20 a0) u2; let u23 := R.symm 11 1 (r4_4 hr9872 (R.symmF u8) (R.symmF u21) (R.symmF u22) (R.symmF u20) u9); let u24 := R.transF2 (R.symm 2 20 a0) u7; let u25 := R.transF2 (R.symm 2 20 a0) (R.symmF u6); let u26 := R.transF2 (R.symm 1 11 u23) u1; let u27 := of_f (fun u_h => c10040 u26 u25 u_h); let u28 := R.transF1 (R.symm 2 13 u27) u12; let u29 := R.transF2 u27 u24; let u30 := R.trans 13 2 20 (R.symm 2 13 u27) a0; let u31 := R.transF2 (R.symm 2 13 u27) u13; let u32 := R.transF1 (R.symm 13 20 u30) u14; let u33 := of_f (fun u_h => c10020 u31 u24 u_h); let u34 := R.transF1 (R.symm 5 27 u33) (R.symmF u3); let u35 := R.symm 19 13 (r4_4 hr9836 (R.symmF u4) (R.symmF u34) (R.symmF u29) (R.symmF u10) u14); let u36 := of_f (fun u_h => c10027 u32 u34 u_h); let u37 := R.transF1 u35 u5; let u38 := R.transF1 (R.symm 14 27 u36) u19; let u39 := of_f (fun u_h => c10007 u26 u_h u37); let u40 := R.transF2 (R.symm 1 14 u39) (R.symmF u0); let u41 := of_f (fun u_h => c10047 u40 u26 u_h); let u42 := R.transF2 u41 u34; let u43 := of_f (fun u_h => c10033 u22 u_h u42); let u44 := R.transF1 (R.symm 1 27 u43) u9; let u45 := of_f (fun u_h => c10025 u_h u44 u38); R.transC u45 (R.symm 13 19 u35) u28
  have c10055 : R.eq 0 20 = true → R.eq 0 27 = false → R.eq 10 18 = false → R.eq 2 13 = false → R.eq 13 27 = false → R.eq 18 20 = false → False := fun a0 a1 a2 _ a4 a5 => let u0 := hm9833; let u1 := hm9839; let u2 := hm9844; let u3 := hm9851; let u4 := hm9885; let u5 := hm9886; let u6 := hm9891; let u7 := hm9916; let u8 := hm9925; let u9 := hm9933; let u10 := hm9944; let u11 := hm9948; let u12 := hm9951; let u13 := hm9967; let u14 := hm9972; let u15 := of_t (fun u_h => c10054 u_h); let u16 := R.transF1 (R.symm 0 20 a0) (R.symmF u7); let u17 := R.symm 27 10 (r4_2 hr9852 (R.symmF u14) (R.symmF a4) (R.symmF u11) (R.symmF a2) (R.symmF u10)); let u18 := of_f (fun u_h => c10013 u16 u_h u15); let u19 := R.trans 2 10 27 u18 u17; let u20 := R.transF1 (R.symm 2 27 u19) u3; let u21 := R.transF2 (R.symm 0 20 a0) (R.symmF a5); let u22 := R.symm 27 4 (r4_1 hr9834 (R.symmF u14) (R.symmF a1) (R.symmF u1) (R.symmF u21) (R.symmF u2)); let u23 := R.transF1 (R.symm 4 27 u22) (R.symmF u4); let u24 := R.transF1 u22 u20; let u25 := of_f (fun u_h => c10041 u21 u24 u_h); let u26 := R.transF2 (R.symm 1 18 u25) (R.symmF u11); let u27 := R.symm 19 13 (r4_4 hr9836 (R.symmF u5) (R.symmF u23) (R.symmF a4) (R.symmF u8) u12); let u28 := R.transF1 u17 u23; let u29 := R.transF1 u27 u6; let u30 := of_f (fun u_h => c10047 u_h u26 u28); let u31 := of_f (fun u_h => c10007 u26 u_h u29); R.transC (R.symm 1 9 u30) u31 u0
  have c10056 : R.eq 2 27 = true → R.eq 1 20 = false → False := fun a0 a1 => let u0 := hm9851; let u1 := hm9875; let u2 := hm9908; let u3 := hm9914; let u4 := hm9916; let u5 := hm9941; let u6 := hm9944; let u7 := hm9948; let u8 := hm9967; let u9 := hm9972; let u10 := hm9982; let u11 := of_t (fun u_h => c10054 u_h); let u12 := R.transF1 (R.symm 2 27 a0) u5; let u13 := of_f (fun u_h => c10013 a1 u_h u11); let u14 := R.transF2 (R.symm 2 10 u13) u6; let u15 := R.transF1 (R.symm 2 27 a0) u0; let u16 := of_f (fun u_h => c10033 a1 u15 u_h); let u17 := R.transF2 (R.symm 2 27 a0) (R.symmF u9); let u18 := of_f (fun u_h => c10026 u14 u17 u_h); let u19 := R.transF1 (R.symm 2 27 a0) (R.symmF u14); let u20 := R.transF2 (R.symm 10 27 u16) (R.symmF u9); let u21 := R.transF2 u18 u1; let u22 := of_t (fun u_h => c10055 u_h u12 u20 u14 u19 u21); let u23 := R.symm 11 1 (r4_4 hr9872 (R.symmF u3) (R.symmF u22) (R.symmF a1) (R.symmF u10) u4); let u24 := R.symm 27 11 (r4_1 hr9829 (R.symmF u2) (R.symmF u12) (R.symmF u3) (R.symmF u22) (R.symmF u10)); R.transC u23 u24 u15
  have c10057 : R.eq 1 20 = false → False := fun a0 => let u0 := hm9839; let u1 := hm9844; let u2 := hm9885; let u3 := hm9886; let u4 := hm9908; let u5 := hm9912; let u6 := hm9916; let u7 := hm9917; let u8 := hm9925; let u9 := hm9940; let u10 := hm9941; let u11 := hm9944; let u12 := hm9948; let u13 := hm9959; let u14 := hm9963; let u15 := hm9967; let u16 := hm9970; let u17 := hm9972; let u18 := hm9979; let u19 := of_t (fun u_h => c10054 u_h); let u20 := of_t (fun u_h => c10056 u_h a0); let u21 := of_f (fun u_h => c10013 a0 u_h u19); let u22 := of_f (fun u_h => c9997 u19 u20 u_h); let u23 := R.transF1 (R.symm 2 10 u21) u10; let u24 := R.transF2 u21 u20; let u25 := R.transF2 (R.symm 2 10 u21) u11; let u26 := R.transF2 (R.symm 12 27 u22) (R.symmF u17); let u27 := R.transF1 (R.symm 12 27 u22) (R.symmF u5); let u28 := R.symm 18 10 (r4_4 hr9852 (R.symmF u17) (R.symmF u27) (R.symmF u24) (R.symmF u12) (R.symmF u11)); let u29 := of_f (fun u_h => c10033 a0 u_h u24); let u30 := of_f (fun u_h => c10026 u25 u_h u26); let u31 := R.transF1 (R.symm 10 18 u28) u23; let u32 := R.transF1 (R.symm 10 18 u28) u15; let u33 := R.transF1 (R.symm 1 27 u29) u6; let u34 := R.transF2 (R.symm 1 27 u29) (R.symmF u3); let u35 := R.transF2 (R.symm 2 18 u30) (R.symmF u9); let u36 := of_f (fun u_h => c10041 u31 u_h u32); let u37 := R.symm 27 4 (r4_1 hr9834 (R.symmF u17) (R.symmF u33) (R.symmF u0) (R.symmF u31) (R.symmF u1)); let u38 := R.transF2 (R.symm 1 4 u36) u2; let u39 := R.symm 19 3 (r4_1 hr9888 (R.symmF u8) (R.symmF u34) (R.symmF u13) (R.symmF u38) (R.symmF u18)); let u40 := R.transF1 (R.symm 4 27 u37) (R.symmF u2); let u41 := of_f (fun u_h => c10002 u38 u35 u_h); let u42 := R.transF1 (R.symm 3 19 u39) u35; let u43 := of_f (fun u_h => c10009 u42 u20 u_h); let u44 := R.transF1 (R.symm 8 27 u43) (R.symmF u14); let u45 := R.transF2 u41 u19; c10027 u45 u40 u44
  exact let u0 := hm9833; let u1 := hm9851; let u2 := hm9886; let u3 := hm9908; let u4 := hm9912; let u5 := hm9914; let u6 := hm9916; let u7 := hm9925; let u8 := hm9940; let u9 := hm9941; let u10 := hm9948; let u11 := hm9951; let u12 := hm9959; let u13 := hm9963; let u14 := hm9970; let u15 := hm9972; let u16 := hm9976; let u17 := hm9979; let u18 := hm9982; let u19 := of_t (fun u_h => c10054 u_h); let u20 := of_f (fun u_h => c10057 u_h); let u21 := R.transF1 (R.symm 1 20 u20) u6; let u22 := R.transF2 (R.symm 1 20 u20) u3; let u23 := R.transF2 (R.symm 1 20 u20) (R.symmF u14); let u24 := R.transF2 (R.symm 1 20 u20) (R.symmF u5); let u25 := of_f (fun u_h => c10022 u_h u21 u19); let u26 := R.transF2 (R.symm 0 12 u25) u4; let u27 := of_f (fun u_h => c10001 u26 u24 u_h); let u28 := R.transF2 (R.symm 1 13 u27) u10; let u29 := R.transF2 (R.symm 1 13 u27) (R.symmF u11); let u30 := R.symm 27 3 (r4_1 hr9903 (R.symmF u15) (R.symmF u22) (R.symmF u8) (R.symmF u28) (R.symmF u17)); let u31 := R.symm 14 3 (r4_1 hr9832 (R.symmF u0) (R.symmF u23) (R.symmF u12) (R.symmF u29) (R.symmF u17)); let u32 := R.transF2 (R.symm 3 27 u30) (R.symmF u2); let u33 := R.trans 14 3 27 (R.symm 3 14 u31) u30; let u34 := R.symm 19 1 (r4_2 hr9888 (R.symmF u7) (R.symmF u32) (R.symmF u12) (R.symmF u29) (R.symmF u17)); let u35 := R.transF1 (R.symm 14 27 u33) u16; let u36 := R.transF1 (R.symm 14 27 u33) u13; let u37 := R.transF1 (R.symm 1 19 u34) u6; let u38 := R.transF1 (R.symm 1 19 u34) (R.symmF u1); let u39 := of_f (fun u_h => c10025 u37 u_h u35); let u40 := of_f (fun u_h => c10009 u38 u_h u36); R.transC u39 (R.symm 2 27 u40) u9

theorem bad24_134 : ¬ PathGood 2 4 (codeToTourney 8 8209) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 8209 c
  have hm9860 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9927 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm10009 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9830 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9866 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm10023 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9945 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm9994 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9877 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9964 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm10006 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9923 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm9942 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9974 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm9845 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9944 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm9844 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm10008 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm10019 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9871 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm9904 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm10026 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9890 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm9935 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9931 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9939 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm9972 : R.eq 4 13 = false := hm2_of hnomono 1 3 5 rfl
  have hm9936 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9920 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9921 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm9838 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm9859 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9867 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9889 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9902 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9955 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9981 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm9985 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm9878 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9946 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9975 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9984 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9841 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm10016 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hr9870 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 4 = false → R.eq 17 2 = false → R.eq 17 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 7 6 2 1 3 rfl
  have hr9883 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 4 3 2 1 rfl
  have hr9910 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr9938 : R.eq 13 14 = false → R.eq 13 8 = false → R.eq 13 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 3 5 4 2 1 rfl
  have hr9952 : R.eq 20 11 = false → R.eq 20 4 = false → R.eq 20 3 = false → R.eq 11 4 = false → R.eq 11 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 6 5 1 3 0 rfl
  have hr9953 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 7 6 2 0 1 rfl
  have hr9956 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 1 = false → R.eq 18 5 = false → R.eq 18 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 7 6 3 2 0 rfl
  have hr9957 : R.eq 8 2 = false → R.eq 8 4 = false → R.eq 8 3 = false → R.eq 2 4 = false → R.eq 2 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 4 2 1 3 0 rfl
  have hr9960 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 7 6 3 2 1 rfl
  have hr9963 : R.eq 14 7 = false → R.eq 14 4 = false → R.eq 14 5 = false → R.eq 7 4 = false → R.eq 7 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 5 4 1 3 2 rfl
  have hr9978 : R.eq 16 4 = false → R.eq 16 5 = false → R.eq 16 1 = false → R.eq 4 5 = false → R.eq 4 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 1 3 2 0 rfl
  have hr9986 : R.eq 17 2 = false → R.eq 17 4 = false → R.eq 17 3 = false → R.eq 2 4 = false → R.eq 2 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 6 2 1 3 0 rfl
  have hr9992 : R.eq 7 4 = false → R.eq 7 5 = false → R.eq 7 1 = false → R.eq 4 5 = false → R.eq 4 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 4 1 3 2 0 rfl
  have hr10001 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have hr10002 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 4 = false → R.eq 20 11 = false → R.eq 20 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 7 6 5 1 3 rfl
  have hr10003 : R.eq 4 13 = false → R.eq 4 12 = false → R.eq 4 1 = false → R.eq 13 12 = false → R.eq 13 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 1 3 5 2 0 rfl
  have hr10027 : R.eq 27 16 = false → R.eq 27 4 = false → R.eq 27 13 = false → R.eq 16 4 = false → R.eq 16 13 = false → R.eq 4 13 = false → False := hr4_of hnorain 7 6 1 3 5 rfl
  have hr10034 : R.eq 27 20 = false → R.eq 27 10 = false → R.eq 27 0 = false → R.eq 20 10 = false → R.eq 20 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 7 6 5 0 1 rfl
  have hr9843 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 3 = false → R.eq 19 9 = false → R.eq 19 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 7 6 4 3 0 rfl
  have hr9851 : R.eq 27 16 = false → R.eq 27 4 = false → R.eq 27 3 = false → R.eq 16 4 = false → R.eq 16 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 7 6 1 3 0 rfl
  have hr9900 : R.eq 12 2 = false → R.eq 12 4 = false → R.eq 12 3 = false → R.eq 2 4 = false → R.eq 2 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 5 2 1 3 0 rfl
  have hr9848 : R.eq 27 16 = false → R.eq 27 4 = false → R.eq 27 5 = false → R.eq 16 4 = false → R.eq 16 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 7 6 1 3 2 rfl
  have hr9833 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have hr9853 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 7 6 3 0 1 rfl
  have hr9846 : R.eq 13 12 = false → R.eq 13 1 = false → R.eq 13 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 3 5 2 0 1 rfl
  have hr9832 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr9850 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 10 = false → R.eq 18 13 = false → R.eq 18 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 7 6 3 5 0 rfl
  have hr9835 : R.eq 20 10 = false → R.eq 20 0 = false → R.eq 20 4 = false → R.eq 10 0 = false → R.eq 10 4 = false → R.eq 0 4 = false → False := hr4_of hnorain 6 5 0 1 3 rfl
  have c10041 : R.eq 2 27 = false → R.eq 4 17 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9927; let u2 := hm10009; hr9870 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10045 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9866; let u2 := hm10023; hr9883 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10061 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9945; let u2 := hm9994; hr9910 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10072 : R.eq 2 13 = false → R.eq 2 14 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9964; let u2 := hm10006; hr9938 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10080 : R.eq 3 11 = false → R.eq 3 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm9923; let u1 := hm9942; let u2 := hm9974; hr9952 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10081 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm9944; let u2 := hm10009; hr9953 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10083 : R.eq 1 18 = false → R.eq 1 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm10008; let u2 := hm10019; hr9956 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10084 : R.eq 2 3 = false → R.eq 3 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9923; let u2 := hm9927; hr9957 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u1)
  have c10085 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm10019; let u2 := hm10023; hr9960 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10088 : R.eq 4 14 = false → R.eq 5 7 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9871; let u1 := hm9904; let u2 := hm10026; hr9963 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10097 : R.eq 1 4 = false → R.eq 1 16 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm9871; let u1 := hm9890; let u2 := hm10008; hr9978 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10102 : R.eq 2 3 = false → R.eq 3 17 = false → R.eq 4 17 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm9923; let u2 := hm9927; hr9986 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u1)
  have c10108 : R.eq 1 4 = false → R.eq 1 7 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm9871; let u1 := hm9904; let u2 := hm10008; hr9992 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10114 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9866; let u2 := hm10008; hr10001 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10115 : R.eq 4 20 = false → R.eq 4 27 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9935; let u1 := hm9942; let u2 := hm9974; hr10002 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10116 : R.eq 1 4 = false → R.eq 1 13 = false → R.eq 4 12 = false → False := fun a0 a1 a2 => let u0 := hm9931; let u1 := hm9939; let u2 := hm9972; hr10003 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c10130 : R.eq 4 27 = false → R.eq 13 16 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9890; let u1 := hm9936; let u2 := hm9972; hr10027 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10136 : R.eq 0 20 = false → R.eq 0 27 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9920; let u1 := hm9921; let u2 := hm9935; hr10034 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10140 : R.eq 13 27 = true → R.eq 1 27 = false → R.eq 4 20 = true → False := fun a0 a1 a2 => let u0 := hm9838; let u1 := hm9845; let u2 := hm9859; let u3 := hm9867; let u4 := hm9889; let u5 := hm9902; let u6 := hm9927; let u7 := hm9945; let u8 := hm9955; let u9 := hm9972; let u10 := hm9981; let u11 := hm9985; let u12 := hm9994; let u13 := hm10009; let u14 := R.transF1 (R.symm 13 27 a0) u10; let u15 := R.transF1 (R.symm 13 27 a0) u9; let u16 := R.transF1 (R.symm 4 20 a2) u0; let u17 := R.transF2 (R.symm 4 20 a2) (R.symmF u4); let u18 := of_f (fun u_h => c10136 u16 u_h u14); let u19 := R.transF1 (R.symm 0 27 u18) (R.symmF u7); let u20 := R.transF1 a0 a1; let u21 := of_f (fun u_h => c10116 u_h u20 u17); let u22 := R.transF2 u21 u1; let u23 := of_f (fun u_h => c10041 u_h u22 u15); let u24 := R.transF2 (R.symm 2 27 u23) (R.symmF u19); let u25 := R.transF1 (R.symm 13 27 a0) u11; let u26 := R.symm 19 3 (r4_4 hr9843 (R.symmF u5) (R.symmF u25) (R.symmF u19) (R.symmF u8) (R.symmF u12)); let u27 := R.transF2 u21 u3; let u28 := of_f (fun u_h => c10084 u24 u_h u27); R.transC (R.symm 3 8 u28) u26 u2
  have c10141 : R.eq 0 27 = true → R.eq 4 20 = true → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9845; let u1 := hm9866; let u2 := hm9871; let u3 := hm9878; let u4 := hm9889; let u5 := hm9890; let u6 := hm9902; let u7 := hm9923; let u8 := hm9927; let u9 := hm9936; let u10 := hm9939; let u11 := hm9944; let u12 := hm9945; let u13 := hm9946; let u14 := hm9955; let u15 := hm9964; let u16 := hm9985; let u17 := hm9994; let u18 := hm10008; let u19 := hm10009; let u20 := hm10023; let u21 := hm10026; let u22 := R.transF1 (R.symm 0 27 a0) (R.symmF u11); let u23 := R.transF1 (R.symm 0 27 a0) (R.symmF u12); let u24 := R.transF2 (R.symm 4 20 a1) (R.symmF u4); let u25 := R.symm 16 3 (r4_4 hr9851 (R.symmF u9) (R.symmF a2) (R.symmF u23) (R.symmF u5) (R.symmF u7)); let u26 := of_t (fun u_h => c10140 u_h u22 a1); let u27 := of_f (fun u_h => c10130 a2 u_h u26); let u28 := R.transF1 (R.symm 13 16 u27) (R.symmF u15); let u29 := R.transF1 (R.symm 13 16 u27) u10; let u30 := R.transF2 (R.symm 3 16 u25) (R.symmF u28); let u31 := R.transF2 (R.symm 3 16 u25) (R.symmF u29); let u32 := r4_4 hr9900 (R.symmF u13) (R.symmF u24) (R.symmF u31) u8 (R.symmF u7); let u33 := R.transF2 (R.symm 2 3 u32) u23; let u34 := R.transF2 (R.symm 2 3 u32) u17; let u35 := R.transF2 (R.symm 2 3 u32) u30; let u36 := of_f (fun u_h => c10041 u33 u_h a2); let u37 := of_f (fun u_h => c10045 u34 u35 u_h); let u38 := R.transF1 u36 u0; let u39 := R.transF2 (R.symm 5 14 u37) (R.symmF u21); let u40 := R.transF2 (R.symm 5 14 u37) u28; let u41 := of_f (fun u_h => c10116 u38 u_h u24); let u42 := of_f (fun u_h => c10108 u38 u_h u39); let u43 := R.symm 27 5 (r4_2 hr9848 (R.symmF u9) (R.symmF a2) (R.symmF u5) (R.symmF u40) u2); let u44 := R.transF2 (R.symm 1 7 u42) u3; let u45 := R.transF1 (R.symm 5 27 u43) (R.symmF u1); let u46 := R.transF2 u41 u44; hr9833 (R.symmF u6) (R.symmF u45) (R.symmF u26) (R.symmF u14) (R.symmF u46) u16
  have c10142 : R.eq 1 27 = false → R.eq 0 27 = false → R.eq 4 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 a3 => let u0 := hm9838; let u1 := hm9859; let u2 := hm9871; let u3 := hm9878; let u4 := hm9890; let u5 := hm9902; let u6 := hm9923; let u7 := hm9927; let u8 := hm9936; let u9 := hm9945; let u10 := hm9955; let u11 := hm9964; let u12 := hm9985; let u13 := hm9994; let u14 := hm10006; let u15 := hm10009; let u16 := hm10023; let u17 := hm10026; let u18 := of_f (fun u_h => c10130 a2 u_h a3); let u19 := R.transF1 (R.symm 13 16 u18) (R.symmF u11); let u20 := of_f (fun u_h => c10081 u_h a1 a0); let u21 := R.transF1 (R.symm 0 17 u20) (R.symmF u9); let u22 := R.transF1 (R.symm 0 17 u20) (R.symmF u0); let u23 := of_f (fun u_h => c10041 u_h u22 a2); let u24 := of_f (fun u_h => c10102 u_h u21 u22); let u25 := R.trans 3 2 27 (R.symm 2 3 u24) u23; let u26 := R.transF1 (R.symm 3 27 u25) (R.symmF u13); let u27 := R.symm 19 13 (r4_4 hr9833 (R.symmF u5) (R.symmF u26) (R.symmF a3) (R.symmF u10) u12); let u28 := R.transF1 u27 u3; let u29 := R.transF2 (R.symm 2 27 u23) (R.symmF a3); let u30 := R.transF1 (R.symm 2 27 u23) (R.symmF u16); let u31 := R.transF1 u27 u1; let u32 := of_f (fun u_h => c10072 u29 u_h u31); let u33 := R.trans 3 2 14 (R.symm 2 3 u24) u32; let u34 := R.transF1 (R.symm 3 14 u33) (R.symmF u6); let u35 := R.symm 16 5 (r4_4 hr9848 (R.symmF u8) (R.symmF a2) (R.symmF u30) (R.symmF u4) u2); let u36 := R.transF2 (R.symm 5 16 u35) (R.symmF u19); let u37 := R.trans 5 16 13 u35 (R.symm 13 16 u18); let u38 := of_f (fun u_h => c10088 u34 u_h u36); R.transC (R.symm 5 7 u38) u37 u28
  have c10143 : R.eq 4 27 = false → R.eq 11 27 = false → False := fun a0 a1 => let u0 := hm9838; let u1 := hm9889; let u2 := hm9981; let u3 := of_f (fun u_h => c10115 u_h a0 a1); let u4 := R.transF2 (R.symm 4 20 u3) (R.symmF u1); let u5 := of_t (fun u_h => c10141 u_h u3 a0); let u6 := R.transF1 (R.symm 4 20 u3) u0; let u7 := of_f (fun u_h => c10136 u6 u5 u_h); let u8 := R.transF1 (R.symm 10 27 u7) (R.symmF u2); let u9 := of_f (fun u_h => c10142 u_h u5 a0 u8); let u10 := R.transF2 (R.symm 1 27 u9) (R.symmF u8); let u11 := R.transF2 (R.symm 1 27 u9) (R.symmF a0); c10116 u11 u10 u4
  have c10144 : R.eq 4 27 = true → False := fun a0 => let u0 := hm9838; let u1 := hm9871; let u2 := hm9923; let u3 := hm9927; let u4 := hm9931; let u5 := hm9939; let u6 := hm9944; let u7 := hm9945; let u8 := hm9946; let u9 := hm9972; let u10 := hm9975; let u11 := hm9984; let u12 := hm10008; let u13 := hm10019; let u14 := hm10023; let u15 := R.transF1 (R.symm 4 27 a0) u0; let u16 := R.transF1 (R.symm 4 27 a0) u2; let u17 := R.transF1 (R.symm 4 27 a0) u3; let u18 := R.transF1 (R.symm 4 27 a0) (R.symmF u1); let u19 := of_f (fun u_h => c10085 u_h u17 u18); let u20 := R.transF1 (R.symm 4 27 a0) (R.symmF u9); let u21 := R.symm 18 0 (r4_4 hr9853 (R.symmF u13) (R.symmF u16) (R.symmF u15) (R.symmF u10) (R.symmF u7)); let u22 := R.transF1 (R.symm 2 18 u19) (R.symmF u8); let u23 := R.transF1 (R.symm 0 18 u21) (R.symmF u6); let u24 := of_f (fun u_h => c10083 u23 u_h u18); let u25 := R.transF2 (R.symm 1 27 u24) (R.symmF u20); let u26 := R.transF2 (R.symm 0 18 u21) (R.symmF u11); let u27 := R.symm 12 0 (r4_4 hr9846 (R.symmF u5) (R.symmF u25) (R.symmF u26) (R.symmF u4) (R.symmF u6)); R.transC (R.symm 0 12 u27) u21 u22
  have c10159 : R.eq 0 27 = false → False := fun a0 => let u0 := hm9838; let u1 := hm9841; let u2 := hm9878; let u3 := hm9889; let u4 := hm9902; let u5 := hm9923; let u6 := hm9931; let u7 := hm9935; let u8 := hm9936; let u9 := hm9939; let u10 := hm9944; let u11 := hm9945; let u12 := hm9955; let u13 := hm9964; let u14 := hm9974; let u15 := hm9985; let u16 := hm9994; let u17 := hm10008; let u18 := hm10016; let u19 := hm10026; let u20 := of_t (fun u_h => c10144 u_h); let u21 := of_f (fun u_h => c10143 u20 u_h); let u22 := R.transF1 (R.symm 11 27 u21) (R.symmF u1); let u23 := of_f (fun u_h => c10130 u20 u_h u22); let u24 := R.transF1 (R.symm 13 16 u23) (R.symmF u13); let u25 := of_f (fun u_h => c10142 u_h a0 u20 u22); let u26 := R.transF2 (R.symm 1 27 u25) (R.symmF u7); let u27 := R.transF2 (R.symm 1 27 u25) (R.symmF u22); let u28 := R.transF2 (R.symm 1 27 u25) (R.symmF u20); let u29 := of_f (fun u_h => c10116 u28 u27 u_h); let u30 := R.transF1 (R.symm 4 12 u29) u0; let u31 := R.symm 20 0 (r4_2 hr9832 (R.symmF u3) (R.symmF u26) (R.symmF u6) (R.symmF u30) (R.symmF u10)); let u32 := R.symm 13 0 (r4_2 hr9846 (R.symmF u9) (R.symmF u27) (R.symmF u6) (R.symmF u30) (R.symmF u10)); let u33 := R.transF2 (R.symm 1 27 u25) (R.symmF u8); let u34 := R.transF2 (R.symm 4 12 u29) u3; let u35 := R.transF1 (R.symm 0 20 u31) (R.symmF u11); let u36 := of_f (fun u_h => c10080 u_h u35 u34); let u37 := R.trans 3 11 27 u36 u21; let u38 := R.transF2 (R.symm 0 20 u31) (R.symmF u18); let u39 := R.transF2 (R.symm 0 13 u32) (R.symmF u15); let u40 := of_f (fun u_h => c10097 u28 u33 u_h); let u41 := R.transF1 (R.symm 3 27 u37) (R.symmF u16); let u42 := R.symm 19 13 (r4_4 hr9833 (R.symmF u4) (R.symmF u41) (R.symmF u22) (R.symmF u12) u15); let u43 := of_f (fun u_h => c10061 u39 u38 u_h); let u44 := R.transF2 (R.symm 5 16 u40) (R.symmF u24); let u45 := R.trans 5 16 13 u40 (R.symm 13 16 u23); let u46 := R.transF1 u42 u2; let u47 := R.transF1 (R.symm 3 14 u43) (R.symmF u5); let u48 := of_f (fun u_h => c10088 u47 u_h u44); R.transC (R.symm 5 7 u48) u45 u46
  have c10187 : R.eq 4 12 = true → False := fun a0 => let u0 := hm9838; let u1 := hm9841; let u2 := hm9866; let u3 := hm9878; let u4 := hm9889; let u5 := hm9902; let u6 := hm9920; let u7 := hm9921; let u8 := hm9931; let u9 := hm9935; let u10 := hm9939; let u11 := hm9944; let u12 := hm9945; let u13 := hm9955; let u14 := hm9974; let u15 := hm9981; let u16 := hm9984; let u17 := hm9985; let u18 := hm9994; let u19 := hm10008; let u20 := hm10016; let u21 := hm10019; let u22 := hm10026; let u23 := of_t (fun u_h => c10144 u_h); let u24 := of_f (fun u_h => c10143 u23 u_h); let u25 := R.transF1 (R.symm 11 27 u24) (R.symmF u1); let u26 := of_f (fun u_h => c10159 u_h); let u27 := R.transF1 (R.symm 0 27 u26) (R.symmF u11); let u28 := R.transF1 (R.symm 0 27 u26) (R.symmF u12); let u29 := R.transF1 (R.symm 0 27 u26) (R.symmF u7); let u30 := of_t (fun u_h => c10141 u26 u_h u23); let u31 := R.transF2 (R.symm 0 27 u26) (R.symmF u9); let u32 := R.transF2 (R.symm 0 27 u26) (R.symmF u25); let u33 := R.transF1 u24 u28; let u34 := R.symm 18 10 (r4_4 hr9850 (R.symmF u21) (R.symmF u25) (R.symmF u29) (R.symmF u16) (R.symmF u15)); let u35 := R.symm 10 4 (r4_4 hr9835 (R.symmF u6) (R.symmF u31) (R.symmF u30) (R.symmF u7) u0); let u36 := of_f (fun u_h => c10080 u33 u_h u30); let u37 := R.trans 4 10 18 u35 u34; let u38 := R.transF1 (R.symm 3 20 u36) (R.symmF u18); let u39 := R.transF1 (R.symm 4 12 a0) u0; let u40 := R.transF1 a0 u8; let u41 := R.symm 20 1 (r4_1 hr9832 (R.symmF u4) (R.symmF u31) (R.symmF u8) (R.symmF u39) (R.symmF u11)); let u42 := R.symm 13 1 (r4_1 hr9846 (R.symmF u10) (R.symmF u32) (R.symmF u8) (R.symmF u39) (R.symmF u11)); let u43 := R.transF1 (R.symm 4 18 u37) u40; let u44 := R.transF2 (R.symm 1 20 u41) (R.symmF u20); let u45 := R.transF2 (R.symm 1 20 u41) (R.symmF u38); let u46 := of_f (fun u_h => c10083 u43 u27 u_h); let u47 := R.transF1 (R.symm 5 27 u46) (R.symmF u2); let u48 := R.symm 19 13 (r4_4 hr9833 (R.symmF u5) (R.symmF u47) (R.symmF u25) (R.symmF u13) u17); let u49 := R.trans 1 13 19 u42 u48; let u50 := R.transF2 (R.symm 1 19 u49) (R.symmF u3); let u51 := of_f (fun u_h => c10108 u40 u50 u_h); let u52 := R.transF2 (R.symm 5 7 u51) u22; c10114 u45 u44 u52
  exact let u0 := hm9838; let u1 := hm9841; let u2 := hm9845; let u3 := hm9866; let u4 := hm9878; let u5 := hm9890; let u6 := hm9902; let u7 := hm9920; let u8 := hm9921; let u9 := hm9923; let u10 := hm9927; let u11 := hm9935; let u12 := hm9936; let u13 := hm9939; let u14 := hm9945; let u15 := hm9946; let u16 := hm9955; let u17 := hm9964; let u18 := hm9974; let u19 := hm9981; let u20 := hm9984; let u21 := hm9985; let u22 := hm9994; let u23 := hm10008; let u24 := hm10009; let u25 := hm10019; let u26 := hm10023; let u27 := hm10026; let u28 := of_t (fun u_h => c10144 u_h); let u29 := of_f (fun u_h => c10143 u28 u_h); let u30 := R.transF1 (R.symm 11 27 u29) (R.symmF u1); let u31 := of_f (fun u_h => c10130 u28 u_h u30); let u32 := R.transF1 (R.symm 13 16 u31) (R.symmF u17); let u33 := R.transF1 (R.symm 13 16 u31) u13; let u34 := of_f (fun u_h => c10159 u_h); let u35 := R.transF1 (R.symm 0 27 u34) (R.symmF u14); let u36 := R.transF1 (R.symm 0 27 u34) (R.symmF u8); let u37 := of_t (fun u_h => c10141 u34 u_h u28); let u38 := R.transF2 (R.symm 0 27 u34) (R.symmF u11); let u39 := R.symm 16 3 (r4_4 hr9851 (R.symmF u12) (R.symmF u28) (R.symmF u35) (R.symmF u5) (R.symmF u9)); let u40 := R.transF1 u29 u35; let u41 := R.symm 18 10 (r4_4 hr9850 (R.symmF u25) (R.symmF u30) (R.symmF u36) (R.symmF u20) (R.symmF u19)); let u42 := R.symm 10 4 (r4_4 hr9835 (R.symmF u7) (R.symmF u38) (R.symmF u37) (R.symmF u8) u0); let u43 := R.transF2 (R.symm 3 16 u39) (R.symmF u32); let u44 := R.transF2 (R.symm 3 16 u39) (R.symmF u33); let u45 := of_f (fun u_h => c10080 u40 u_h u37); let u46 := R.trans 4 10 18 u42 u41; let u47 := R.transF1 (R.symm 3 20 u45) (R.symmF u22); let u48 := R.transF1 (R.symm 4 18 u46) u10; let u49 := of_t (fun u_h => c10187 u_h); let u50 := r4_4 hr9900 (R.symmF u15) (R.symmF u49) (R.symmF u44) u10 (R.symmF u9); let u51 := R.transF2 (R.symm 2 3 u50) u35; let u52 := R.transF2 (R.symm 2 3 u50) u43; let u53 := R.transF2 (R.symm 2 3 u50) u22; let u54 := of_f (fun u_h => c10041 u51 u_h u28); let u55 := of_f (fun u_h => c10085 u48 u51 u_h); let u56 := of_f (fun u_h => c10045 u53 u52 u_h); let u57 := R.transF1 u54 u2; let u58 := R.transF1 (R.symm 5 27 u55) (R.symmF u3); let u59 := R.transF2 (R.symm 5 14 u56) (R.symmF u27); let u60 := of_f (fun u_h => c10108 u57 u_h u59); let u61 := of_f (fun u_h => c10116 u57 u_h u49); let u62 := R.symm 19 13 (r4_4 hr9833 (R.symmF u6) (R.symmF u58) (R.symmF u30) (R.symmF u16) u21); let u63 := R.transF2 (R.symm 1 7 u60) u4; R.transC u61 u62 u63

theorem bad24_135 : ¬ PathGood 2 4 (codeToTourney 8 8229) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 8229 c
  have hm9853 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9906 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm9939 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9843 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm10024 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9832 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9942 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm9995 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9867 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9870 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9941 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm9844 : R.eq 13 24 = false := R.symmF (hm2_of hnomono 7 3 5 rfl)
  have hm9962 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm10000 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9848 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm10008 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9953 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm10015 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9922 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm9977 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm9959 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm9877 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9892 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm10026 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9921 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9974 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm9901 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9927 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm9902 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9935 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9836 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9932 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9937 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm9950 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9956 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9983 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9986 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm10017 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10020 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm9933 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm9842 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm9885 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9972 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hr9863 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 1 = false → R.eq 11 2 = false → R.eq 11 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 5 1 2 0 rfl
  have hr9881 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 5 4 1 2 0 rfl
  have hr9908 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr9911 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr9928 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 8 = false → R.eq 13 14 = false → R.eq 13 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 3 5 4 2 rfl
  have hr9947 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 7 6 2 0 1 rfl
  have hr9967 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr9969 : R.eq 24 13 = false → R.eq 24 10 = false → R.eq 24 0 = false → R.eq 13 10 = false → R.eq 13 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 7 3 5 0 1 rfl
  have hr9981 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 3 = false → R.eq 8 5 = false → R.eq 8 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 4 2 3 0 rfl
  have hr9988 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 5 2 3 1 rfl
  have hr10006 : R.eq 20 10 = false → R.eq 20 0 = false → R.eq 20 2 = false → R.eq 10 0 = false → R.eq 10 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 6 5 0 1 2 rfl
  have hr10007 : R.eq 9 4 = false → R.eq 9 2 = false → R.eq 9 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 4 3 1 2 0 rfl
  have hr10009 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr10027 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 6 4 2 0 rfl
  have hr10031 : R.eq 27 20 = false → R.eq 27 10 = false → R.eq 27 0 = false → R.eq 20 10 = false → R.eq 20 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 7 6 5 0 1 rfl
  have hr9841 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 2 = false → R.eq 20 11 = false → R.eq 20 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 7 6 5 1 2 rfl
  have hr9834 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr9883 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 3 = false → R.eq 12 5 = false → R.eq 12 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 5 2 3 0 rfl
  have hr9893 : R.eq 13 10 = false → R.eq 13 0 = false → R.eq 13 2 = false → R.eq 10 0 = false → R.eq 10 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 3 5 0 1 2 rfl
  have hr9891 : R.eq 5 13 = false → R.eq 5 10 = false → R.eq 5 0 = false → R.eq 13 10 = false → R.eq 13 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 2 3 5 0 1 rfl
  have hr9845 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 3 = false → R.eq 19 9 = false → R.eq 19 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 7 6 4 3 0 rfl
  have hr9864 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 12 = false → R.eq 18 13 = false → R.eq 18 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 7 6 3 5 2 rfl
  have hr9859 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 4 = false → R.eq 17 5 = false → R.eq 17 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 7 6 2 3 1 rfl
  have hr9876 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 3 = false → R.eq 17 5 = false → R.eq 17 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 7 6 2 3 0 rfl
  have hr9904 : R.eq 19 9 = false → R.eq 19 3 = false → R.eq 19 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 4 3 0 1 rfl
  have hr9849 : R.eq 13 12 = false → R.eq 13 1 = false → R.eq 13 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 3 5 2 0 1 rfl
  have hr9897 : R.eq 12 5 = false → R.eq 12 3 = false → R.eq 12 0 = false → R.eq 5 3 = false → R.eq 5 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 2 3 0 1 rfl
  have c10037 : R.eq 1 11 = false → R.eq 1 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9906; let u2 := hm9939; hr9863 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10040 : R.eq 1 7 = false → R.eq 1 14 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm9843; let u1 := hm9853; let u2 := hm10024; hr9881 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10051 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9942; let u2 := hm9995; hr9908 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10052 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9870; let u2 := hm9941; hr9911 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10060 : R.eq 8 13 = false → R.eq 8 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm9962; let u2 := hm10000; hr9928 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u2)
  have c10069 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9941; let u2 := hm10008; hr9947 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10081 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9953; let u1 := hm10000; let u2 := hm10015; hr9967 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10083 : R.eq 0 13 = false → R.eq 0 24 = false → R.eq 10 24 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm9922; let u2 := hm9977; hr9969 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10091 : R.eq 3 8 = false → R.eq 3 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9953; let u2 := hm9959; hr9981 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10095 : R.eq 4 12 = false → R.eq 4 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm9877; let u1 := hm9892; let u2 := hm10026; hr9988 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10107 : R.eq 0 20 = false → R.eq 2 10 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9921; let u1 := hm9922; let u2 := hm9974; hr10006 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10108 : R.eq 1 4 = false → R.eq 1 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9901; let u2 := hm9927; hr10007 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10109 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9870; let u1 := hm10000; let u2 := hm10015; hr10009 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10120 : R.eq 1 19 = false → R.eq 1 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9867; let u1 := hm9870; let u2 := hm9902; hr10027 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10123 : R.eq 0 20 = false → R.eq 0 27 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9921; let u1 := hm9922; let u2 := hm9935; hr10031 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10128 : R.eq 2 27 = false → R.eq 11 27 = false → False := fun a0 a1 => let u0 := hm9836; let u1 := hm9853; let u2 := hm9867; let u3 := hm9892; let u4 := hm9901; let u5 := hm9902; let u6 := hm9906; let u7 := hm9921; let u8 := hm9922; let u9 := hm9927; let u10 := hm9932; let u11 := hm9935; let u12 := hm9937; let u13 := hm9939; let u14 := hm9941; let u15 := hm9942; let u16 := hm9950; let u17 := hm9953; let u18 := hm9956; let u19 := hm9959; let u20 := hm9962; let u21 := hm9974; let u22 := hm9977; let u23 := hm9983; let u24 := hm9986; let u25 := hm9995; let u26 := hm10000; let u27 := hm10015; let u28 := hm10017; let u29 := hm10020; let u30 := hm10026; let u31 := R.symm 20 2 (r4_4 hr9841 (R.symmF u11) (R.symmF a1) (R.symmF a0) (R.symmF u13) (R.symmF u6)); let u32 := R.transF1 (R.symm 2 20 u31) u21; let u33 := R.transF1 (R.symm 2 20 u31) u1; let u34 := R.transF2 (R.symm 2 20 u31) (R.symmF u7); let u35 := R.transF1 (R.symm 2 20 u31) (R.symmF u29); let u36 := R.transF1 (R.symm 2 20 u31) (R.symmF u9); let u37 := R.symm 12 0 (r4_4 hr9834 (R.symmF u3) (R.symmF u33) (R.symmF u32) (R.symmF u10) (R.symmF u14)); let u38 := of_f (fun u_h => c10095 u_h u36 u35); let u39 := R.transF1 (R.symm 0 12 u37) (R.symmF u15); let u40 := R.transF2 (R.symm 0 12 u37) u12; let u41 := R.transF2 (R.symm 0 12 u37) (R.symmF u30); let u42 := R.trans 0 12 4 u37 (R.symm 4 12 u38); let u43 := R.transF2 u38 u0; let u44 := R.transF1 (R.symm 4 12 u38) (R.symmF u4); let u45 := R.symm 20 3 (r4_2 hr9883 (R.symmF u3) (R.symmF u35) (R.symmF u30) (R.symmF u39) (R.symmF u19)); let u46 := R.symm 13 2 (r4_2 hr9893 (R.symmF u22) (R.symmF u40) (R.symmF u8) (R.symmF u34) u21); let u47 := r4_1 hr9891 u24 (R.symmF u41) (R.symmF u22) (R.symmF u40) (R.symmF u8); let u48 := R.transF2 (R.symm 0 4 u42) u18; let u49 := R.transF2 (R.symm 0 4 u42) u4; let u50 := R.transF2 (R.symm 3 20 u45) u11; let u51 := R.transF2 (R.symm 3 20 u45) (R.symmF u27); let u52 := R.trans 2 20 3 u31 (R.symm 3 20 u45); let u53 := R.trans 3 2 13 (R.symm 2 3 u52) u46; let u54 := R.transF1 (R.symm 5 10 u47) (R.symmF u17); let u55 := of_f (fun u_h => c10083 u40 u48 u_h); let u56 := of_f (fun u_h => c10051 u49 u_h u51); let u57 := R.transF1 (R.symm 10 24 u55) u54; let u58 := R.transF2 u56 u48; let u59 := of_f (fun u_h => c10060 u_h u57 u58); let u60 := R.trans 3 13 8 u53 (R.symm 8 13 u59); let u61 := R.transF2 (R.symm 3 8 u60) u2; let u62 := R.symm 27 9 (r4_1 hr9845 (R.symmF u5) (R.symmF u50) (R.symmF u16) (R.symmF u61) (R.symmF u25)); let u63 := R.transF1 (R.symm 9 27 u62) (R.symmF u44); let u64 := R.symm 27 13 (r4_1 hr9864 (R.symmF u28) (R.symmF u63) (R.symmF u23) (R.symmF u43) (R.symmF u12)); R.transC u46 u64 a0
  have c10129 : R.eq 2 27 = true → False := fun a0 => let u0 := hm9832; let u1 := hm9848; let u2 := hm9853; let u3 := hm9877; let u4 := hm9901; let u5 := hm9902; let u6 := hm9922; let u7 := hm9927; let u8 := hm9933; let u9 := hm9935; let u10 := hm9941; let u11 := hm9942; let u12 := hm9950; let u13 := hm9959; let u14 := hm9962; let u15 := hm9974; let u16 := hm9977; let u17 := hm9986; let u18 := hm9995; let u19 := hm10000; let u20 := hm10008; let u21 := hm10015; let u22 := hm10020; let u23 := R.transF1 (R.symm 2 27 a0) u15; let u24 := R.transF1 (R.symm 2 27 a0) u2; let u25 := R.transF2 (R.symm 2 27 a0) (R.symmF u9); let u26 := R.transF1 (R.symm 2 27 a0) (R.symmF u7); let u27 := R.transF1 (R.symm 2 27 a0) (R.symmF u22); let u28 := of_f (fun u_h => c10069 u_h u23 u24); let u29 := R.symm 17 4 (r4_4 hr9859 (R.symmF u20) (R.symmF u27) (R.symmF u26) (R.symmF u8) (R.symmF u3)); let u30 := R.transF1 (R.symm 0 17 u28) (R.symmF u11); let u31 := R.transF2 (R.symm 0 17 u28) (R.symmF u8); let u32 := R.trans 0 17 4 u28 (R.symm 4 17 u29); let u33 := R.transF2 (R.symm 0 4 u32) u4; let u34 := R.transF1 u29 u1; let u35 := R.symm 27 3 (r4_2 hr9876 (R.symmF u20) (R.symmF u27) (R.symmF u8) (R.symmF u30) (R.symmF u13)); let u36 := R.transF2 (R.symm 3 27 u35) (R.symmF u5); let u37 := R.trans 2 27 3 a0 (R.symm 3 27 u35); let u38 := R.symm 19 0 (r4_2 hr9904 (R.symmF u12) (R.symmF u36) (R.symmF u18) (R.symmF u33) (R.symmF u11)); let u39 := R.transF2 (R.symm 2 3 u37) u18; let u40 := R.transF1 (R.symm 0 19 u38) (R.symmF u10); let u41 := R.transF1 (R.symm 0 19 u38) (R.symmF u31); let u42 := of_f (fun u_h => c10108 u34 u_h u39); let u43 := of_f (fun u_h => c10120 u40 u24 u_h); let u44 := of_f (fun u_h => c10091 u_h u36 u41); let u45 := R.transF2 (R.symm 1 9 u42) u0; let u46 := R.transF2 (R.symm 8 27 u43) (R.symmF u9); let u47 := R.transF2 (R.symm 3 8 u44) u19; let u48 := of_f (fun u_h => c10051 u33 u_h u47); let u49 := of_f (fun u_h => c10109 u45 u_h u46); let u50 := R.transF1 (R.symm 1 20 u49) u10; let u51 := of_f (fun u_h => c10107 u50 u_h u25); let u52 := R.transF1 (R.symm 2 10 u51) (R.symmF u22); let u53 := R.symm 13 0 (r4_4 hr9891 u17 u52 (R.symmF u31) (R.symmF u16) (R.symmF u6)); R.transC (R.symm 0 13 u53) u48 u14
  have c10137 : R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 => let u0 := hm9842; let u1 := hm9870; let u2 := hm9885; let u3 := hm9902; let u4 := hm9906; let u5 := hm9922; let u6 := hm9939; let u7 := hm9941; let u8 := hm9953; let u9 := hm9977; let u10 := hm9986; let u11 := hm10000; let u12 := hm10015; let u13 := hm10020; let u14 := hm10024; let u15 := of_t (fun u_h => c10129 u_h); let u16 := of_f (fun u_h => c10128 u15 u_h); let u17 := R.transF1 (R.symm 11 27 u16) (R.symmF u0); let u18 := of_f (fun u_h => c10107 a0 u_h a1); let u19 := R.transF2 u18 u15; let u20 := R.transF1 (R.symm 2 10 u18) (R.symmF u13); let u21 := of_f (fun u_h => c10123 a0 u_h u19); let u22 := R.transF1 (R.symm 0 27 u21) (R.symmF u7); let u23 := R.transF1 u16 u22; let u24 := of_f (fun u_h => c10037 u23 u_h a1); let u25 := R.transF2 (R.symm 0 27 u21) (R.symmF u3); let u26 := R.transF2 (R.symm 0 27 u21) (R.symmF u17); let u27 := R.symm 5 0 (r4_2 hr9891 u10 u20 (R.symmF u9) (R.symmF u26) (R.symmF u5)); let u28 := R.transF2 (R.symm 1 20 u24) (R.symmF u12); let u29 := R.transF1 (R.symm 1 20 u24) (R.symmF u1); let u30 := R.transF2 u27 a0; let u31 := R.transF2 (R.symm 0 5 u27) u8; let u32 := of_f (fun u_h => c10081 u_h u30 u29); let u33 := of_f (fun u_h => c10052 u31 u25 u_h); let u34 := R.transF1 (R.symm 5 14 u32) u13; let u35 := R.transF2 (R.symm 1 19 u33) (R.symmF u2); c10040 u35 u28 u34
  have c10138 : R.eq 2 20 = false → False := fun a0 => let u0 := hm9842; let u1 := hm9892; let u2 := hm9906; let u3 := hm9932; let u4 := hm9937; let u5 := hm9939; let u6 := hm9941; let u7 := hm9942; let u8 := hm9959; let u9 := hm9972; let u10 := hm9983; let u11 := hm9986; let u12 := hm10017; let u13 := hm10026; let u14 := of_t (fun u_h => c10129 u_h); let u15 := of_f (fun u_h => c10128 u14 u_h); let u16 := R.transF1 (R.symm 11 27 u15) (R.symmF u0); let u17 := of_f (fun u_h => c10137 u_h a0); let u18 := R.transF1 (R.symm 0 20 u17) (R.symmF u6); let u19 := R.transF2 (R.symm 0 20 u17) (R.symmF u1); let u20 := of_f (fun u_h => c10037 u_h u18 a0); let u21 := R.trans 1 11 27 u20 u15; let u22 := R.transF2 (R.symm 1 11 u20) u0; let u23 := R.transF1 (R.symm 1 27 u21) (R.symmF u3); let u24 := R.symm 18 12 (r4_4 hr9864 (R.symmF u12) (R.symmF u16) (R.symmF u23) (R.symmF u10) (R.symmF u4)); let u25 := R.symm 13 0 (r4_2 hr9849 (R.symmF u4) (R.symmF u22) (R.symmF u3) (R.symmF u19) (R.symmF u6)); let u26 := R.transF1 u24 u9; let u27 := R.transF2 (R.symm 0 13 u25) (R.symmF u11); hr9897 (R.symmF u13) (R.symmF u26) (R.symmF u19) (R.symmF u8) (R.symmF u27) (R.symmF u7)
  exact let u0 := hm9836; let u1 := hm9842; let u2 := hm9853; let u3 := hm9867; let u4 := hm9892; let u5 := hm9901; let u6 := hm9902; let u7 := hm9921; let u8 := hm9922; let u9 := hm9927; let u10 := hm9932; let u11 := hm9935; let u12 := hm9937; let u13 := hm9941; let u14 := hm9942; let u15 := hm9950; let u16 := hm9953; let u17 := hm9956; let u18 := hm9959; let u19 := hm9962; let u20 := hm9974; let u21 := hm9977; let u22 := hm9983; let u23 := hm9986; let u24 := hm9995; let u25 := hm10000; let u26 := hm10015; let u27 := hm10017; let u28 := hm10020; let u29 := hm10026; let u30 := of_t (fun u_h => c10129 u_h); let u31 := of_f (fun u_h => c10128 u30 u_h); let u32 := R.transF1 (R.symm 11 27 u31) (R.symmF u1); let u33 := of_f (fun u_h => c10138 u_h); let u34 := R.transF1 (R.symm 2 20 u33) u20; let u35 := R.transF1 (R.symm 2 20 u33) u2; let u36 := R.transF2 (R.symm 2 20 u33) (R.symmF u7); let u37 := R.transF1 (R.symm 2 20 u33) (R.symmF u28); let u38 := R.transF1 (R.symm 2 20 u33) (R.symmF u9); let u39 := R.symm 12 0 (r4_4 hr9834 (R.symmF u4) (R.symmF u35) (R.symmF u34) (R.symmF u10) (R.symmF u13)); let u40 := of_f (fun u_h => c10095 u_h u38 u37); let u41 := R.transF1 (R.symm 0 12 u39) (R.symmF u14); let u42 := R.transF2 (R.symm 0 12 u39) u12; let u43 := R.transF2 (R.symm 0 12 u39) (R.symmF u29); let u44 := R.trans 0 12 4 u39 (R.symm 4 12 u40); let u45 := R.transF2 u40 u0; let u46 := R.transF1 (R.symm 4 12 u40) (R.symmF u5); let u47 := R.symm 20 3 (r4_2 hr9883 (R.symmF u4) (R.symmF u37) (R.symmF u29) (R.symmF u41) (R.symmF u18)); let u48 := R.symm 13 2 (r4_2 hr9893 (R.symmF u21) (R.symmF u42) (R.symmF u8) (R.symmF u36) u20); let u49 := r4_1 hr9891 u23 (R.symmF u43) (R.symmF u21) (R.symmF u42) (R.symmF u8); let u50 := R.transF2 (R.symm 0 4 u44) u17; let u51 := R.transF2 (R.symm 0 4 u44) u5; let u52 := R.symm 27 12 (r4_2 hr9864 (R.symmF u27) (R.symmF u32) (R.symmF u22) (R.symmF u45) (R.symmF u12)); let u53 := R.transF2 (R.symm 3 20 u47) u11; let u54 := R.transF2 (R.symm 3 20 u47) (R.symmF u26); let u55 := R.trans 2 20 3 u33 (R.symm 3 20 u47); let u56 := R.transF1 (R.symm 5 10 u49) (R.symmF u16); let u57 := of_f (fun u_h => c10083 u42 u50 u_h); let u58 := of_f (fun u_h => c10051 u51 u_h u54); let u59 := R.transF1 (R.symm 12 27 u52) u46; let u60 := R.symm 19 3 (r4_4 hr9845 (R.symmF u6) (R.symmF u59) (R.symmF u53) (R.symmF u15) (R.symmF u24)); let u61 := R.trans 3 2 13 (R.symm 2 3 u55) u48; let u62 := R.transF1 (R.symm 10 24 u57) u56; let u63 := R.transF2 u58 u50; let u64 := R.transF2 (R.symm 3 19 u60) (R.symmF u3); let u65 := R.transF1 (R.symm 3 13 u61) (R.symmF u64); c10060 u65 u62 u63

theorem bad24_136 : ¬ PathGood 2 4 (codeToTourney 8 8236) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 8236 c
  have hm9849 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm10000 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm10036 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9850 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9891 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9917 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9908 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm9922 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9903 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9942 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm10048 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm9974 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9916 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9937 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm9964 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10038 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm9949 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10034 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10041 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9874 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9884 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9967 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm10043 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9858 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9934 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm9950 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9952 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9956 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm9876 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9843 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9861 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9919 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm9954 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10057 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9856 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9946 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm10027 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9832 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm9834 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9980 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm10003 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm10004 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm9841 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9918 : R.eq 3 13 = false := hm2_of hnomono 0 3 5 rfl
  have hr9933 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 11 = false → R.eq 18 13 = false → R.eq 18 11 = false → R.eq 13 11 = false → False := hr4_of hnorain 7 6 3 5 1 rfl
  have hr9940 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 7 6 4 1 2 rfl
  have hr9944 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 3 = false → R.eq 19 6 = false → R.eq 19 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 7 6 4 0 3 rfl
  have hr9979 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 3 = false → R.eq 12 1 = false → R.eq 12 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 6 5 2 0 3 rfl
  have hr9983 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr9987 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 4 3 1 2 rfl
  have hr9989 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 5 = false → R.eq 7 2 = false → R.eq 7 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 6 4 1 2 3 rfl
  have hr9999 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10001 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 4 = false → R.eq 8 5 = false → R.eq 8 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 4 2 3 1 rfl
  have hr10005 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 5 2 3 1 rfl
  have hr10018 : R.eq 14 6 = false → R.eq 14 3 = false → R.eq 14 4 = false → R.eq 6 3 = false → R.eq 6 4 = false → R.eq 3 4 = false → False := hr4_of hnorain 5 4 0 3 1 rfl
  have hr10044 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 3 = false → R.eq 16 0 = false → R.eq 16 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 7 6 1 0 3 rfl
  have hr10056 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 3 = false → R.eq 8 1 = false → R.eq 8 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 6 4 2 0 3 rfl
  have hr9829 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9848 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 2 = false → R.eq 20 11 = false → R.eq 20 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 7 6 5 1 2 rfl
  have hr9840 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 3 = false → R.eq 17 1 = false → R.eq 17 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 7 6 2 0 3 rfl
  have hr9867 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 4 = false → R.eq 17 5 = false → R.eq 17 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 7 6 2 3 1 rfl
  have hr9886 : R.eq 2 5 = false → R.eq 2 13 = false → R.eq 2 14 = false → R.eq 5 13 = false → R.eq 5 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 1 2 3 5 4 rfl
  have hr9854 : R.eq 19 7 = false → R.eq 19 0 = false → R.eq 19 3 = false → R.eq 7 0 = false → R.eq 7 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 6 4 1 0 3 rfl
  have hr9889 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 7 6 3 5 4 rfl
  have hr9839 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have hr9837 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 7 6 3 1 0 rfl
  have c10092 : R.eq 11 18 = false → R.eq 11 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9849; let u1 := hm10000; let u2 := hm10036; hr9933 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10096 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9891; let u2 := hm9917; hr9940 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10099 : R.eq 3 19 = false → R.eq 3 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9908; let u1 := hm9917; let u2 := hm9922; hr9944 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10117 : R.eq 1 20 = false → R.eq 3 12 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm9903; let u1 := hm9942; let u2 := hm10048; hr9979 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10119 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9891; let u1 := hm9917; let u2 := hm9974; hr9983 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10123 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm9916; let u1 := hm9937; let u2 := hm9964; hr9987 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10125 : R.eq 2 19 = false → R.eq 5 7 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9891; let u2 := hm10038; hr9989 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10134 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9949; let u1 := hm10034; let u2 := hm10041; hr9999 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10135 : R.eq 4 8 = false → R.eq 4 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9874; let u1 := hm9884; let u2 := hm9967; hr10001 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10137 : R.eq 4 12 = false → R.eq 4 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm9884; let u1 := hm9903; let u2 := hm10043; hr10005 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10148 : R.eq 3 14 = false → R.eq 4 6 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9908; let u2 := hm9934; hr10018 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10164 : R.eq 0 27 = false → R.eq 3 16 = false → R.eq 3 27 = false → False := fun a0 a1 a2 => let u0 := hm9950; let u1 := hm9952; let u2 := hm9956; hr10044 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10174 : R.eq 1 19 = false → R.eq 3 8 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm9874; let u1 := hm9876; let u2 := hm10048; hr10056 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10179 : R.eq 7 27 = true → R.eq 11 27 = false → False := fun a0 a1 => let u0 := hm9843; let u1 := hm9850; let u2 := hm9861; let u3 := hm9919; let u4 := hm9934; let u5 := hm9949; let u6 := hm9954; let u7 := hm9956; let u8 := hm9974; let u9 := hm10038; let u10 := hm10043; let u11 := hm10048; let u12 := hm10057; let u13 := R.transF1 (R.symm 7 27 a0) u8; let u14 := R.symm 20 0 (r4_4 hr9829 (R.symmF u5) (R.symmF a1) (R.symmF u13) (R.symmF u6) (R.symmF u12)); let u15 := R.transF1 (R.symm 7 27 a0) u1; let u16 := R.symm 20 2 (r4_4 hr9848 (R.symmF u5) (R.symmF a1) (R.symmF u15) (R.symmF u6) (R.symmF u3)); let u17 := R.transF1 (R.symm 0 20 u14) (R.symmF u7); let u18 := R.transF1 (R.symm 0 20 u14) (R.symmF u0); let u19 := R.transF1 (R.symm 2 20 u16) u2; let u20 := R.transF1 (R.symm 2 20 u16) (R.symmF u9); let u21 := of_f (fun u_h => c10137 u_h u18 u20); let u22 := of_f (fun u_h => c10117 u19 u_h u17); R.transC u22 (R.symm 4 12 u21) u4
  have c10180 : R.eq 11 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9843; let u1 := hm9850; let u2 := hm9856; let u3 := hm9861; let u4 := hm9884; let u5 := hm9919; let u6 := hm9934; let u7 := hm9946; let u8 := hm9949; let u9 := hm9954; let u10 := hm9956; let u11 := hm9974; let u12 := hm10027; let u13 := hm10034; let u14 := hm10038; let u15 := hm10041; let u16 := hm10048; let u17 := hm10057; let u18 := of_t (fun u_h => c10179 u_h a0); let u19 := of_f (fun u_h => c10134 u_h u18 a1); let u20 := R.transF1 (R.symm 7 20 u19) u11; let u21 := R.transF1 (R.symm 7 20 u19) u1; let u22 := R.symm 27 0 (r4_2 hr9829 (R.symmF u8) (R.symmF a0) (R.symmF u9) (R.symmF u20) (R.symmF u17)); let u23 := R.transF1 (R.symm 0 27 u22) (R.symmF u10); let u24 := R.symm 27 2 (r4_2 hr9848 (R.symmF u8) (R.symmF a0) (R.symmF u9) (R.symmF u21) (R.symmF u5)); let u25 := R.transF1 (R.symm 0 27 u22) (R.symmF u0); let u26 := R.transF1 (R.symm 2 27 u24) u3; let u27 := R.transF1 (R.symm 2 27 u24) (R.symmF u14); let u28 := R.symm 17 3 (r4_4 hr9840 (R.symmF u12) (R.symmF u26) (R.symmF u23) (R.symmF u2) u16); let u29 := R.symm 17 4 (r4_4 hr9867 (R.symmF u12) (R.symmF u27) (R.symmF u25) (R.symmF u7) (R.symmF u4)); R.transC u28 (R.symm 4 17 u29) u6
  have c10181 : R.eq 7 27 = false → R.eq 11 27 = true → False := fun a0 a1 => let u0 := hm9832; let u1 := hm9843; let u2 := hm9861; let u3 := hm9917; let u4 := hm9919; let u5 := hm9934; let u6 := hm10038; let u7 := hm10057; let u8 := R.transF1 (R.symm 11 27 a1) u7; let u9 := R.transF1 (R.symm 11 27 a1) u4; let u10 := of_f (fun u_h => c10096 u_h u9 a0); let u11 := R.transF1 (R.symm 2 19 u10) u2; let u12 := R.transF1 (R.symm 2 19 u10) (R.symmF u6); let u13 := R.transF1 (R.symm 2 19 u10) (R.symmF u0); let u14 := of_f (fun u_h => c10119 u_h u8 a0); let u15 := R.transF1 (R.symm 0 19 u14) (R.symmF u1); let u16 := of_f (fun u_h => c10135 u_h u15 u12); let u17 := R.transF1 (R.symm 4 8 u16) u5; let u18 := of_f (fun u_h => c10174 u11 u17 u_h); let u19 := R.transF2 (R.symm 3 19 u18) u3; let u20 := R.transF2 (R.symm 3 19 u18) (R.symmF u13); c10164 u8 u20 u19
  have c10182 : R.eq 2 19 = true → R.eq 0 27 = false → R.eq 3 8 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9861; let u2 := hm9917; let u3 := R.transF1 (R.symm 2 19 a0) u1; let u4 := R.transF1 (R.symm 2 19 a0) (R.symmF u0); let u5 := of_f (fun u_h => c10174 u3 a2 u_h); let u6 := R.transF2 (R.symm 3 19 u5) u2; let u7 := R.transF2 (R.symm 3 19 u5) (R.symmF u4); c10164 a1 u7 u6
  have c10183 : R.eq 4 19 = false → R.eq 0 27 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9934; let u2 := hm9980; let u3 := hm10003; let u4 := hm10004; let u5 := hm10038; let u6 := hm10041; let u7 := of_f (fun u_h => c10135 u_h a0 a2); let u8 := R.transF1 (R.symm 4 8 u7) u1; let u9 := of_t (fun u_h => c10182 u_h a1 u8); let u10 := of_f (fun u_h => c10123 u_h u9 a0); let u11 := of_f (fun u_h => c10125 u9 u_h a2); let u12 := R.transF2 (R.symm 2 9 u10) u0; let u13 := R.transF2 (R.symm 2 9 u10) u4; let u14 := R.transF2 (R.symm 5 7 u11) u6; hr9886 u5 u13 u12 u3 u14 u2
  have c10184 : R.eq 4 19 = true → R.eq 4 14 = false → False := fun a0 a1 => let u0 := hm9843; let u1 := hm9891; let u2 := hm9922; let u3 := hm9934; let u4 := hm9956; let u5 := hm9974; let u6 := hm10041; let u7 := R.transF1 (R.symm 4 19 a0) u0; let u8 := R.transF1 (R.symm 4 19 a0) u3; let u9 := R.transF2 (R.symm 4 19 a0) (R.symmF u2); let u10 := R.symm 7 3 (r4_4 hr9854 (R.symmF u1) (R.symmF u7) (R.symmF u8) (R.symmF u5) u4); let u11 := of_f (fun u_h => c10148 u_h u9 a1); R.transC (R.symm 3 7 u10) u11 u6
  have c10185 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9841; let u1 := hm9849; let u2 := hm9917; let u3 := hm9919; let u4 := hm9964; let u5 := hm9980; let u6 := hm10000; let u7 := hm10003; let u8 := hm10004; let u9 := hm10036; let u10 := hm10038; let u11 := hm10057; let u12 := of_f (fun u_h => c10180 u_h a0); let u13 := R.transF1 (R.symm 11 27 u12) u11; let u14 := R.transF1 (R.symm 11 27 u12) u3; let u15 := R.transF1 (R.symm 11 27 u12) (R.symmF u1); let u16 := R.symm 18 14 (r4_4 hr9889 (R.symmF u9) (R.symmF u15) (R.symmF a0) (R.symmF u6) u5); let u17 := R.transF1 u16 u0; let u18 := of_t (fun u_h => c10184 u_h u17); let u19 := of_f (fun u_h => c10183 u18 u13 u_h); let u20 := R.transF1 (R.symm 5 19 u19) (R.symmF u7); let u21 := R.symm 27 9 (r4_1 hr9839 (R.symmF u2) (R.symmF u15) (R.symmF u4) (R.symmF u20) u8); let u22 := R.transF1 (R.symm 5 19 u19) u10; let u23 := R.transF1 u21 u14; c10123 u23 u22 u18
  exact let u0 := hm9834; let u1 := hm9841; let u2 := hm9843; let u3 := hm9858; let u4 := hm9917; let u5 := hm9918; let u6 := hm9934; let u7 := hm9956; let u8 := hm9964; let u9 := hm9980; let u10 := hm10000; let u11 := hm10004; let u12 := hm10036; let u13 := hm10041; let u14 := hm10057; let u15 := of_f (fun u_h => c10185 u_h); let u16 := R.transF1 (R.symm 14 27 u15) u3; let u17 := R.transF1 (R.symm 14 27 u15) u9; let u18 := R.transF1 (R.symm 14 27 u15) u0; let u19 := R.transF1 (R.symm 14 27 u15) u13; let u20 := R.symm 19 13 (r4_4 hr9839 (R.symmF u4) (R.symmF u18) (R.symmF u17) (R.symmF u8) u11); let u21 := of_t (fun u_h => c10181 u19 u_h); let u22 := R.transF1 (R.symm 13 19 u20) u5; let u23 := of_f (fun u_h => c10092 u_h u21 u17); let u24 := of_f (fun u_h => c10099 u22 u_h u16); let u25 := R.transF1 (R.symm 11 18 u23) u14; let u26 := R.transF1 (R.symm 3 27 u24) u7; let u27 := R.transF1 (R.symm 3 27 u24) (R.symmF u6); hr9837 (R.symmF u12) (R.symmF u27) (R.symmF u26) (R.symmF u1) (R.symmF u25) (R.symmF u2)

theorem bad24_137 : ¬ PathGood 2 4 (codeToTourney 8 8292) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 8292 c
  have hm9838 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9958 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm10072 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9880 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9892 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm10052 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9902 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm9931 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9848 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm10035 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9849 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9899 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9932 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9876 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9994 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9832 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm9858 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm9972 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9964 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9975 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm9978 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10068 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm10085 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9863 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm9951 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9973 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10002 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9971 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm10019 : R.eq 6 15 = false := R.symmF (hm2_of hnomono 6 0 4 rfl)
  have hm10070 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10078 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9891 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm9854 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9905 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm10062 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9999 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10079 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9874 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm10048 : R.eq 10 26 = false := R.symmF (hm2_of hnomono 7 5 0 rfl)
  have hm9976 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm10016 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm10026 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm10082 : R.eq 15 27 = false := R.symmF (hm2_of hnomono 7 6 0 rfl)
  have hm9935 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm9967 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm10038 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm10074 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm9991 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9834 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm10008 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm10039 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hr9904 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 2 = false → R.eq 18 4 = false → R.eq 18 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 7 6 3 1 2 rfl
  have hr9927 : R.eq 26 14 = false → R.eq 26 8 = false → R.eq 26 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 5 4 2 0 rfl
  have hr9936 : R.eq 6 9 = false → R.eq 6 4 = false → R.eq 6 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 0 4 3 1 2 rfl
  have hr9955 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 11 = false → R.eq 18 13 = false → R.eq 18 11 = false → R.eq 13 11 = false → False := hr4_of hnorain 7 6 3 5 1 rfl
  have hr9962 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 7 6 4 1 2 rfl
  have hr9977 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 7 6 4 2 3 rfl
  have hr9982 : R.eq 27 16 = false → R.eq 27 2 = false → R.eq 27 1 = false → R.eq 16 2 = false → R.eq 16 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 7 6 1 2 0 rfl
  have hr9983 : R.eq 18 13 = false → R.eq 18 12 = false → R.eq 18 1 = false → R.eq 13 12 = false → R.eq 13 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 6 3 5 2 0 rfl
  have hr9987 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 6 = false → R.eq 11 0 = false → R.eq 11 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 6 5 1 0 4 rfl
  have hr9990 : R.eq 27 20 = false → R.eq 27 10 = false → R.eq 27 6 = false → R.eq 20 10 = false → R.eq 20 6 = false → R.eq 10 6 = false → False := hr4_of hnorain 7 6 5 0 4 rfl
  have hr10010 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 7 6 4 1 0 rfl
  have hr10029 : R.eq 15 6 = false → R.eq 15 7 = false → R.eq 15 2 = false → R.eq 6 7 = false → R.eq 6 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 0 4 1 2 rfl
  have hr10034 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10036 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 4 = false → R.eq 8 5 = false → R.eq 8 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 4 2 3 1 rfl
  have hr10040 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 6 = false → R.eq 17 1 = false → R.eq 17 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 7 6 2 0 4 rfl
  have hr10066 : R.eq 26 12 = false → R.eq 26 5 = false → R.eq 26 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 7 5 2 3 1 rfl
  have hr9830 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9889 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 6 = false → R.eq 16 0 = false → R.eq 16 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 7 6 1 0 4 rfl
  have hr9897 : R.eq 27 15 = false → R.eq 27 6 = false → R.eq 27 8 = false → R.eq 15 6 = false → R.eq 15 8 = false → R.eq 6 8 = false → False := hr4_of hnorain 7 6 0 4 2 rfl
  have hr9847 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 2 = false → R.eq 20 11 = false → R.eq 20 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 7 6 5 1 2 rfl
  have hr9860 : R.eq 5 13 = false → R.eq 5 10 = false → R.eq 5 6 = false → R.eq 13 10 = false → R.eq 13 6 = false → R.eq 10 6 = false → False := hr4_of hnorain 2 3 5 0 4 rfl
  have hr9836 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have c10103 : R.eq 2 18 = false → R.eq 2 27 = false → R.eq 4 27 = false → False := fun a0 a1 a2 => let u0 := hm9838; let u1 := hm9958; let u2 := hm10072; hr9904 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10120 : R.eq 1 14 = false → R.eq 1 26 = false → R.eq 8 26 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm9892; let u2 := hm10052; hr9927 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10126 : R.eq 2 6 = false → R.eq 4 6 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9902; let u1 := hm9931; let u2 := hm9958; hr9936 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c10139 : R.eq 11 18 = false → R.eq 11 27 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm10035; let u2 := hm10072; hr9955 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10144 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9849; let u1 := hm9899; let u2 := hm9932; hr9962 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10151 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9876; let u1 := hm9932; let u2 := hm9994; hr9977 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10154 : R.eq 1 16 = false → R.eq 1 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9858; let u2 := hm9972; hr9982 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10155 : R.eq 1 13 = false → R.eq 1 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm9964; let u1 := hm9975; let u2 := hm10035; hr9983 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10158 : R.eq 0 20 = false → R.eq 6 11 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm9978; let u1 := hm10068; let u2 := hm10085; hr9987 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10161 : R.eq 6 20 = false → R.eq 6 27 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9863; let u1 := hm9951; let u2 := hm9973; hr9990 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10172 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9899; let u1 := hm9932; let u2 := hm10002; hr10010 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10187 : R.eq 2 6 = false → R.eq 2 15 = false → R.eq 7 15 = false → False := fun a0 a1 a2 => let u0 := hm9849; let u1 := hm9971; let u2 := hm10019; hr10029 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10192 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9973; let u1 := hm10070; let u2 := hm10078; hr10034 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10193 : R.eq 4 8 = false → R.eq 4 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm9876; let u1 := hm9891; let u2 := hm9994; hr10036 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10195 : R.eq 1 27 = false → R.eq 6 17 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9854; let u1 := hm9905; let u2 := hm10062; hr10040 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10215 : R.eq 4 12 = false → R.eq 4 26 = false → R.eq 5 26 = false → False := fun a0 a1 a2 => let u0 := hm9891; let u1 := hm9999; let u2 := hm10079; hr10066 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10226 : R.eq 7 20 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9874; let u1 := hm9971; let u2 := hm9973; let u3 := hm9978; let u4 := hm10002; let u5 := hm10048; let u6 := hm10068; let u7 := hm10085; let u8 := R.transF1 (R.symm 7 20 a0) u4; let u9 := R.transF1 (R.symm 7 20 a0) u1; let u10 := R.transF1 (R.symm 26 27 a1) u5; let u11 := R.transF1 (R.symm 26 27 a1) u0; let u12 := of_f (fun u_h => c10161 u9 u_h u10); let u13 := R.symm 27 0 (r4_2 hr9830 (R.symmF u2) (R.symmF u11) (R.symmF u3) (R.symmF u8) (R.symmF u7)); R.transC u13 (R.symm 6 27 u12) u6
  have c10227 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9874; let u1 := hm9892; let u2 := hm9971; let u3 := hm9973; let u4 := hm9978; let u5 := hm10002; let u6 := hm10048; let u7 := hm10068; let u8 := hm10070; let u9 := hm10078; let u10 := hm10085; let u11 := of_t (fun u_h => c10226 u_h a0); let u12 := R.transF1 (R.symm 26 27 a0) u1; let u13 := of_f (fun u_h => c10192 u11 u_h u12); let u14 := R.transF1 (R.symm 7 27 u13) u5; let u15 := R.transF1 (R.symm 7 27 u13) u2; let u16 := R.transF1 (R.symm 26 27 a0) u6; let u17 := of_f (fun u_h => c10161 u_h u15 u16); let u18 := R.transF1 (R.symm 6 20 u17) u7; let u19 := R.symm 27 11 (r4_1 hr9830 (R.symmF u3) (R.symmF u14) (R.symmF u4) (R.symmF u18) (R.symmF u10)); R.transC u19 (R.symm 26 27 a0) u0
  have c10228 : R.eq 7 27 = true → R.eq 11 27 = false → False := fun a0 a1 => let u0 := hm9832; let u1 := hm9838; let u2 := hm9849; let u3 := hm9880; let u4 := hm9905; let u5 := hm9958; let u6 := hm9971; let u7 := hm9972; let u8 := hm9973; let u9 := hm9976; let u10 := hm9978; let u11 := hm9994; let u12 := hm10002; let u13 := hm10016; let u14 := hm10019; let u15 := hm10026; let u16 := hm10035; let u17 := hm10052; let u18 := hm10068; let u19 := hm10072; let u20 := hm10078; let u21 := hm10079; let u22 := hm10082; let u23 := hm10085; let u24 := of_t (fun u_h => c10227 u_h); let u25 := R.transF1 (R.symm 7 27 a0) u6; let u26 := R.transF2 (R.symm 7 27 a0) (R.symmF u22); let u27 := R.transF1 (R.symm 7 27 a0) (R.symmF u20); let u28 := R.transF1 (R.symm 7 27 a0) u12; let u29 := R.symm 20 0 (r4_4 hr9830 (R.symmF u8) (R.symmF a1) (R.symmF u28) (R.symmF u10) (R.symmF u23)); let u30 := R.symm 16 6 (r4_4 hr9889 (R.symmF u7) (R.symmF u28) (R.symmF u25) (R.symmF u9) u18); let u31 := R.transF1 (R.symm 6 16 u30) u4; let u32 := R.transF1 u30 u0; let u33 := of_f (fun u_h => c10187 u32 u_h u26); let u34 := R.transF1 (R.symm 2 15 u33) (R.symmF u5); let u35 := R.transF1 (R.symm 7 27 a0) u2; let u36 := of_f (fun u_h => c10154 u31 u_h u35); let u37 := R.transF2 (R.symm 1 27 u36) (R.symmF u24); let u38 := R.transF2 (R.symm 1 27 u36) (R.symmF u27); let u39 := R.transF2 (R.symm 1 27 u36) (R.symmF u19); let u40 := R.transF1 (R.symm 1 27 u36) (R.symmF u3); let u41 := of_f (fun u_h => c10120 u38 u37 u_h); let u42 := R.symm 15 8 (r4_4 hr9897 (R.symmF u22) (R.symmF u25) (R.symmF u40) (R.symmF u14) u13); let u43 := R.transF1 (R.symm 8 26 u41) u11; let u44 := R.trans 15 8 26 (R.symm 8 15 u42) u41; let u45 := R.transF1 (R.symm 15 26 u44) u34; let u46 := of_f (fun u_h => c10215 u_h u45 u43); let u47 := R.transF2 u46 u1; let u48 := of_f (fun u_h => c10155 u_h u39 u47); let u49 := R.transF1 (R.symm 0 20 u29) (R.symmF u18); let u50 := of_f (fun u_h => c10161 u49 u25 u_h); let u51 := R.trans 1 27 10 u36 (R.symm 10 27 u50); R.transC (R.symm 1 10 u51) u48 u15
  have c10229 : R.eq 11 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9848; let u1 := hm9849; let u2 := hm9858; let u3 := hm9863; let u4 := hm9935; let u5 := hm9967; let u6 := hm9971; let u7 := hm9973; let u8 := hm9978; let u9 := hm10002; let u10 := hm10026; let u11 := hm10038; let u12 := hm10062; let u13 := hm10068; let u14 := hm10070; let u15 := hm10074; let u16 := hm10078; let u17 := hm10085; let u18 := of_t (fun u_h => c10228 u_h a0); let u19 := of_f (fun u_h => c10192 u_h u18 a1); let u20 := R.transF1 (R.symm 7 20 u19) u9; let u21 := R.transF1 (R.symm 7 20 u19) u6; let u22 := R.transF1 (R.symm 7 20 u19) u1; let u23 := R.symm 27 0 (r4_2 hr9830 (R.symmF u7) (R.symmF a0) (R.symmF u8) (R.symmF u20) (R.symmF u17)); let u24 := of_f (fun u_h => c10158 u20 u_h u21); let u25 := R.symm 27 2 (r4_2 hr9847 (R.symmF u7) (R.symmF a0) (R.symmF u8) (R.symmF u22) (R.symmF u4)); let u26 := R.transF1 (R.symm 2 27 u25) (R.symmF u15); let u27 := R.transF1 (R.symm 0 27 u23) (R.symmF u13); let u28 := R.transF2 (R.symm 6 11 u24) u0; let u29 := R.transF1 (R.symm 2 27 u25) u2; let u30 := of_f (fun u_h => c10161 u21 u27 u_h); let u31 := of_f (fun u_h => c10195 u29 u_h u27); let u32 := R.transF1 u30 u26; let u33 := R.transF1 u31 u5; hr9860 u11 u32 u33 (R.symmF u10) (R.symmF u28) (R.symmF u3)
  have c10230 : R.eq 7 27 = false → R.eq 11 27 = true → False := fun a0 a1 => let u0 := hm9935; let u1 := hm9958; let u2 := hm9991; let u3 := hm10016; let u4 := hm10068; let u5 := hm10074; let u6 := hm10085; let u7 := R.transF1 (R.symm 11 27 a1) u6; let u8 := R.transF1 (R.symm 11 27 a1) u0; let u9 := of_f (fun u_h => c10144 u_h u8 a0); let u10 := of_f (fun u_h => c10172 u_h u7 a0); let u11 := R.transF2 (R.symm 2 19 u9) (R.symmF u2); let u12 := R.transF1 (R.symm 2 19 u9) (R.symmF u5); let u13 := R.transF1 (R.symm 2 19 u9) (R.symmF u1); let u14 := R.transF1 (R.symm 0 19 u10) (R.symmF u4); let u15 := of_f (fun u_h => c10193 u_h u13 u12); let u16 := R.transF2 (R.symm 2 19 u9) (R.symmF u14); let u17 := R.transF2 (R.symm 4 8 u15) (R.symmF u3); c10126 u16 u17 u11
  have c10231 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9832; let u1 := hm9838; let u2 := hm9848; let u3 := hm9880; let u4 := hm9905; let u5 := hm9935; let u6 := hm9958; let u7 := hm9971; let u8 := hm9972; let u9 := hm9976; let u10 := hm9994; let u11 := hm10016; let u12 := hm10019; let u13 := hm10035; let u14 := hm10052; let u15 := hm10068; let u16 := hm10072; let u17 := hm10079; let u18 := hm10082; let u19 := hm10085; let u20 := of_t (fun u_h => c10227 u_h); let u21 := of_f (fun u_h => c10229 u_h a0); let u22 := of_f (fun u_h => c10230 u_h u21); let u23 := R.transF1 (R.symm 11 27 u21) u19; let u24 := R.transF1 (R.symm 11 27 u21) u5; let u25 := R.transF1 (R.symm 11 27 u21) (R.symmF u2); let u26 := R.transF1 (R.symm 7 27 u22) u7; let u27 := R.transF2 (R.symm 7 27 u22) (R.symmF u18); let u28 := R.symm 16 6 (r4_4 hr9889 (R.symmF u8) (R.symmF u23) (R.symmF u26) (R.symmF u9) u15); let u29 := R.transF1 (R.symm 6 16 u28) u4; let u30 := R.transF1 u28 u0; let u31 := of_f (fun u_h => c10154 u29 u_h u24); let u32 := of_f (fun u_h => c10187 u30 u_h u27); let u33 := R.transF2 (R.symm 1 27 u31) (R.symmF u20); let u34 := R.transF2 (R.symm 1 27 u31) (R.symmF a0); let u35 := R.transF2 (R.symm 1 27 u31) (R.symmF u16); let u36 := R.transF2 (R.symm 1 27 u31) (R.symmF u25); let u37 := R.transF1 (R.symm 1 27 u31) (R.symmF u3); let u38 := R.transF1 (R.symm 2 15 u32) (R.symmF u6); let u39 := of_f (fun u_h => c10120 u34 u33 u_h); let u40 := of_f (fun u_h => c10155 u36 u35 u_h); let u41 := R.symm 15 8 (r4_4 hr9897 (R.symmF u18) (R.symmF u26) (R.symmF u37) (R.symmF u12) u11); let u42 := R.transF1 (R.symm 8 26 u39) u10; let u43 := R.transF1 u40 u1; let u44 := R.trans 15 8 26 (R.symm 8 15 u41) u39; let u45 := of_f (fun u_h => c10215 u43 u_h u42); R.transC u45 (R.symm 15 26 u44) u38
  exact let u0 := hm9834; let u1 := hm9891; let u2 := hm9932; let u3 := hm9935; let u4 := hm9958; let u5 := hm9991; let u6 := hm9994; let u7 := hm10008; let u8 := hm10035; let u9 := hm10038; let u10 := hm10039; let u11 := hm10052; let u12 := hm10072; let u13 := hm10074; let u14 := hm10078; let u15 := of_f (fun u_h => c10231 u_h); let u16 := R.transF1 (R.symm 14 27 u15) u7; let u17 := R.transF1 (R.symm 14 27 u15) u0; let u18 := R.transF1 (R.symm 14 27 u15) u11; let u19 := R.transF1 (R.symm 14 27 u15) u14; let u20 := R.symm 19 13 (r4_4 hr9836 (R.symmF u2) (R.symmF u17) (R.symmF u16) (R.symmF u5) u10); let u21 := of_t (fun u_h => c10230 u19 u_h); let u22 := R.transF1 (R.symm 13 19 u20) u9; let u23 := of_f (fun u_h => c10139 u_h u21 u16); let u24 := of_f (fun u_h => c10151 u22 u_h u18); let u25 := R.transF1 (R.symm 11 18 u23) u3; let u26 := R.transF1 (R.symm 5 27 u24) u13; let u27 := R.transF1 (R.symm 5 27 u24) u1; c10103 u25 u26 u27

theorem bad24_138 : ¬ PathGood 2 4 (codeToTourney 8 8353) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 8353 c
  have hm9874 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9988 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm10027 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9899 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9951 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10048 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9868 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9907 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9971 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9850 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm10036 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm9830 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm10022 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm10038 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10009 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9953 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm9959 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9835 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9909 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm10041 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9918 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9869 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9945 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm10012 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm10033 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9842 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm9849 : R.eq 7 9 = false := hm2_of hnomono 1 4 3 rfl
  have hm9906 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9941 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9957 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm9958 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm9980 : R.eq 0 7 = false := hm2_of hnomono 0 1 4 rfl
  have hm9982 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm9998 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm10014 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm9848 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm9968 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9841 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm9928 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm9929 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm9949 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm9956 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9994 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm10002 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm9883 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hr9894 : R.eq 13 14 = false → R.eq 13 8 = false → R.eq 13 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 3 5 4 2 0 rfl
  have hr9939 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 6 5 2 3 rfl
  have hr9955 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 7 6 4 2 3 rfl
  have hr9962 : R.eq 13 14 = false → R.eq 13 6 = false → R.eq 13 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 3 5 4 0 1 rfl
  have hr9966 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr9990 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 13 14 = false → R.eq 13 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 6 3 5 4 0 rfl
  have hr9997 : R.eq 18 13 = false → R.eq 18 12 = false → R.eq 18 2 = false → R.eq 13 12 = false → R.eq 13 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 6 3 5 2 1 rfl
  have hr10001 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr10017 : R.eq 27 18 = false → R.eq 27 4 = false → R.eq 27 7 = false → R.eq 18 4 = false → R.eq 18 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 7 6 3 1 4 rfl
  have hr10042 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 7 6 4 0 1 rfl
  have hr10049 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 7 6 4 2 0 rfl
  have hr9872 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 13 = false → R.eq 17 5 = false → R.eq 17 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 7 6 2 3 5 rfl
  have hr9887 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 7 6 3 5 4 rfl
  have hr9862 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 7 6 3 0 1 rfl
  have hr9857 : R.eq 9 13 = false → R.eq 9 12 = false → R.eq 9 1 = false → R.eq 13 12 = false → R.eq 13 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 4 3 5 2 0 rfl
  have hr9864 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 12 = false → R.eq 18 13 = false → R.eq 18 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 7 6 3 5 2 rfl
  have hr9889 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 3 = false → R.eq 12 5 = false → R.eq 12 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 5 2 3 0 rfl
  have hr9833 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have hr9881 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 7 = false → R.eq 20 11 = false → R.eq 20 7 = false → R.eq 11 7 = false → False := hr4_of hnorain 7 6 5 1 4 rfl
  have hr9921 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 10 = false → R.eq 9 13 = false → R.eq 9 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 6 4 3 5 0 rfl
  have c10071 : R.eq 1 13 = false → R.eq 1 14 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9874; let u1 := hm9988; let u2 := hm10027; hr9894 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10094 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9899; let u1 := hm9951; let u2 := hm10048; hr9939 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10101 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm9907; let u2 := hm9971; hr9955 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10104 : R.eq 0 13 = false → R.eq 0 14 = false → R.eq 6 13 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9988; let u2 := hm10036; hr9962 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10108 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm10022; let u2 := hm10038; hr9966 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10123 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9850; let u1 := hm9988; let u2 := hm10009; hr9990 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10128 : R.eq 2 13 = false → R.eq 2 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm9953; let u1 := hm9959; let u2 := hm10009; hr9997 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10131 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9951; let u2 := hm10038; hr10001 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10143 : R.eq 4 27 = false → R.eq 7 18 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9909; let u2 := hm10041; hr10017 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10159 : R.eq 0 19 = false → R.eq 0 27 = false → R.eq 6 27 = false → False := fun a0 a1 a2 => let u0 := hm9907; let u1 := hm9918; let u2 := hm10036; hr10042 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10164 : R.eq 1 19 = false → R.eq 1 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm9874; let u2 := hm9907; hr10049 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10177 : R.eq 5 27 = false → R.eq 2 18 = false → R.eq 5 20 = false → R.eq 13 27 = false → False := fun a0 a1 a2 a3 => let u0 := hm9869; let u1 := hm9945; let u2 := hm9951; let u3 := hm10009; let u4 := hm10012; let u5 := hm10033; let u6 := hm10041; let u7 := hm10048; let u8 := R.symm 17 13 (r4_4 hr9872 (R.symmF u5) (R.symmF a0) (R.symmF a3) (R.symmF u1) u4); let u9 := of_f (fun u_h => c10094 a2 a0 u_h); let u10 := R.transF1 u8 u0; let u11 := R.transF2 (R.symm 12 27 u9) (R.symmF u6); c10128 u10 a1 u11
  have c10178 : R.eq 9 27 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9842; let u1 := hm9849; let u2 := hm9906; let u3 := hm9918; let u4 := hm9941; let u5 := hm9951; let u6 := hm9953; let u7 := hm9957; let u8 := hm9958; let u9 := hm9971; let u10 := hm9980; let u11 := hm9982; let u12 := hm9988; let u13 := hm9998; let u14 := hm10009; let u15 := hm10014; let u16 := hm10022; let u17 := hm10036; let u18 := hm10038; let u19 := hm10041; let u20 := hm10048; let u21 := R.transF1 (R.symm 9 27 a0) u16; let u22 := R.transF2 (R.symm 9 27 a0) (R.symmF u5); let u23 := R.transF1 (R.symm 9 27 a0) u2; let u24 := R.transF1 (R.symm 9 27 a0) u1; let u25 := of_f (fun u_h => c10143 u23 u_h u24); let u26 := R.transF1 (R.symm 9 27 a0) (R.symmF u15); let u27 := R.symm 18 14 (r4_4 hr9887 (R.symmF u19) (R.symmF u26) (R.symmF a1) (R.symmF u14) u12); let u28 := R.transF1 (R.symm 7 18 u25) u10; let u29 := R.symm 27 0 (r4_2 hr9862 (R.symmF u19) (R.symmF u21) (R.symmF u13) (R.symmF u28) (R.symmF u8)); let u30 := R.transF1 (R.symm 7 18 u25) u0; let u31 := R.transF1 u27 u13; let u32 := R.transF1 u27 u28; let u33 := R.transF1 (R.symm 0 27 u29) (R.symmF u7); let u34 := R.transF2 (R.symm 0 27 u29) (R.symmF u26); let u35 := of_f (fun u_h => c10108 u31 u_h u22); let u36 := R.transF1 a0 u33; let u37 := of_f (fun u_h => c10104 u34 u32 u_h); let u38 := R.transF2 u37 u3; let u39 := R.transF1 (R.symm 3 20 u35) (R.symmF u11); let u40 := of_f (fun u_h => c10177 u_h u30 u39 u26); let u41 := R.transF1 (R.symm 5 27 u40) (R.symmF u20); let u42 := R.transF1 (R.symm 5 27 u40) (R.symmF u9); let u43 := R.transF2 (R.symm 9 27 a0) (R.symmF u41); let u44 := R.symm 13 1 (r4_4 hr9857 u15 u43 (R.symmF u36) (R.symmF u6) (R.symmF u4)); let u45 := of_f (fun u_h => c10164 u_h u33 u42); R.transC (R.symm 1 13 u44) u45 u38
  have c10179 : R.eq 5 27 = true → R.eq 3 20 = false → False := fun a0 a1 => let u0 := hm9899; let u1 := hm9951; let u2 := hm9953; let u3 := hm9982; let u4 := hm9998; let u5 := hm10009; let u6 := hm10012; let u7 := hm10041; let u8 := hm10048; let u9 := R.transF1 (R.symm 5 27 a0) (R.symmF u8); let u10 := R.transF2 (R.symm 5 27 a0) (R.symmF u1); let u11 := R.transF1 (R.symm 5 27 a0) (R.symmF u6); let u12 := R.symm 18 12 (r4_4 hr9864 (R.symmF u7) (R.symmF u11) (R.symmF u9) (R.symmF u5) (R.symmF u2)); let u13 := R.symm 12 3 (r4_4 hr9889 (R.symmF u0) (R.symmF u10) (R.symmF a1) (R.symmF u8) (R.symmF u3)); R.transC u13 u12 u4
  have c10180 : R.eq 13 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9830; let u1 := hm9848; let u2 := hm9868; let u3 := hm9899; let u4 := hm9907; let u5 := hm9941; let u6 := hm9945; let u7 := hm9953; let u8 := hm9968; let u9 := hm9988; let u10 := hm10012; let u11 := hm10014; let u12 := hm10022; let u13 := hm10027; let u14 := hm10033; let u15 := hm10038; let u16 := of_t (fun u_h => c10178 u_h a1); let u17 := of_f (fun u_h => c10131 u_h u16 a1); let u18 := R.symm 19 13 (r4_4 hr9833 (R.symmF u4) (R.symmF u16) (R.symmF a0) (R.symmF u8) u11); let u19 := R.transF1 (R.symm 9 20 u17) u12; let u20 := R.transF2 (R.symm 9 20 u17) (R.symmF u3); let u21 := R.transF1 u18 u2; let u22 := of_t (fun u_h => c10179 u_h u19); let u23 := R.symm 17 13 (r4_4 hr9872 (R.symmF u14) (R.symmF u22) (R.symmF a0) (R.symmF u6) u10); let u24 := R.transF1 u23 u1; let u25 := of_f (fun u_h => c10071 u24 u_h u21); let u26 := R.symm 9 1 (r4_2 hr9857 u11 u20 (R.symmF u7) (R.symmF u24) (R.symmF u5)); R.transC (R.symm 1 9 u26) u25 u0
  have c10181 : R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9841; let u1 := hm9849; let u2 := hm9907; let u3 := hm9928; let u4 := hm9929; let u5 := hm9949; let u6 := hm9951; let u7 := hm9956; let u8 := hm9968; let u9 := hm9980; let u10 := hm9994; let u11 := hm10002; let u12 := hm10014; let u13 := hm10038; let u14 := of_f (fun u_h => c10131 u_h a0 a1); let u15 := of_f (fun u_h => c10180 u_h a1); let u16 := R.transF2 (R.symm 9 20 u14) (R.symmF u3); let u17 := R.transF1 (R.symm 9 20 u14) u1; let u18 := R.transF2 (R.symm 13 27 u15) (R.symmF u2); let u19 := R.transF1 (R.symm 13 27 u15) u0; let u20 := R.symm 27 7 (r4_2 hr9881 (R.symmF u6) (R.symmF u19) (R.symmF u7) (R.symmF u17) (R.symmF u10)); let u21 := R.symm 19 10 (r4_2 hr9921 (R.symmF u8) (R.symmF u18) u12 u16 (R.symmF u11)); let u22 := R.transF1 (R.symm 7 27 u20) u9; let u23 := R.transF1 (R.symm 7 27 u20) u5; let u24 := R.transF1 (R.symm 10 19 u21) u4; c10159 u24 u22 u23
  have c10182 : R.eq 14 27 = false → False := fun a0 => let u0 := of_t (fun u_h => c10178 u_h a0); c10181 u0 a0
  exact let u0 := hm9830; let u1 := hm9883; let u2 := hm9907; let u3 := hm9918; let u4 := hm9949; let u5 := hm9958; let u6 := hm9968; let u7 := hm9971; let u8 := hm9980; let u9 := hm9982; let u10 := hm9988; let u11 := hm9998; let u12 := hm10009; let u13 := hm10012; let u14 := hm10014; let u15 := hm10027; let u16 := hm10036; let u17 := hm10041; let u18 := of_f (fun u_h => c10182 u_h); let u19 := R.transF2 (R.symm 14 27 u18) (R.symmF u17); let u20 := R.transF1 (R.symm 14 27 u18) u10; let u21 := R.transF1 (R.symm 14 27 u18) u0; let u22 := R.transF1 (R.symm 14 27 u18) u15; let u23 := R.symm 19 13 (r4_4 hr9833 (R.symmF u2) (R.symmF u21) (R.symmF u20) (R.symmF u6) u14); let u24 := R.transF1 u23 u3; let u25 := R.transF1 (R.symm 13 19 u23) u13; let u26 := of_f (fun u_h => c10123 u24 u_h u19); let u27 := of_f (fun u_h => c10101 u25 u_h u22); let u28 := R.transF1 (R.symm 6 18 u26) u16; let u29 := R.transF1 (R.symm 6 18 u26) (R.symmF u4); let u30 := R.transF1 (R.symm 5 27 u27) u9; let u31 := R.transF1 (R.symm 5 27 u27) u1; let u32 := R.symm 27 0 (r4_2 hr9862 (R.symmF u17) (R.symmF u30) (R.symmF u11) (R.symmF u28) (R.symmF u5)); let u33 := of_f (fun u_h => c10143 u31 u29 u_h); R.transC u32 (R.symm 7 27 u33) u8

theorem bad24_139 : ¬ PathGood 2 4 (codeToTourney 8 9376) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 9376 c
  have hm9911 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9972 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9982 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9832 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9844 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9922 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm10100 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm9878 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm10006 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm10026 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9874 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9923 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9993 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9830 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm9854 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm10080 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm9875 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10028 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10081 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9897 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm9948 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm9976 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm9848 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm9960 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm9862 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm9935 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9884 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm9899 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9967 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm9979 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10021 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm10069 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm10089 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10003 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm10014 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm10046 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm10049 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm10093 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9840 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9966 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm10061 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm9856 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9990 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10051 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hr9916 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 2 = false → R.eq 20 12 = false → R.eq 20 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 7 6 5 2 1 rfl
  have hr9921 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr9958 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 5 = false → R.eq 20 12 = false → R.eq 20 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 7 6 5 2 3 rfl
  have hr9981 : R.eq 18 3 = false → R.eq 18 10 = false → R.eq 18 12 = false → R.eq 3 10 = false → R.eq 3 12 = false → R.eq 10 12 = false → False := hr4_of hnorain 6 3 0 5 2 rfl
  have hr9984 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 7 6 4 2 3 rfl
  have hr10039 : R.eq 17 1 = false → R.eq 17 10 = false → R.eq 17 11 = false → R.eq 1 10 = false → R.eq 1 11 = false → R.eq 10 11 = false → False := hr4_of hnorain 6 2 0 5 1 rfl
  have hr10057 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr10073 : R.eq 2 0 = false → R.eq 2 10 = false → R.eq 2 14 = false → R.eq 0 10 = false → R.eq 0 14 = false → R.eq 10 14 = false → False := hr4_of hnorain 2 1 0 5 4 rfl
  have hr10091 : R.eq 13 12 = false → R.eq 13 2 = false → R.eq 13 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 3 5 2 1 0 rfl
  have hr10096 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 7 = false → R.eq 17 2 = false → R.eq 17 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 7 6 2 1 4 rfl
  have hr10102 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 7 6 5 2 0 rfl
  have hr10106 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 10 = false → R.eq 19 6 = false → R.eq 19 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 7 6 4 0 5 rfl
  have hr9932 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 6 5 4 2 rfl
  have hr9898 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 7 6 3 5 4 rfl
  have hr9946 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 10 = false → R.eq 18 3 = false → R.eq 18 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 7 6 3 0 5 rfl
  have hr9846 : R.eq 27 17 = false → R.eq 27 1 = false → R.eq 27 10 = false → R.eq 17 1 = false → R.eq 17 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 7 6 2 0 5 rfl
  have hr9873 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 13 = false → R.eq 17 5 = false → R.eq 17 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 7 6 2 3 5 rfl
  have hr9835 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have hr9852 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 3 = false → R.eq 19 9 = false → R.eq 19 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 7 6 4 3 0 rfl
  have c10141 : R.eq 2 20 = false → R.eq 2 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9972; let u2 := hm9982; hr9916 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10146 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9844; let u2 := hm9922; hr9921 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10170 : R.eq 5 20 = false → R.eq 5 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9972; let u2 := hm10100; hr9958 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10182 : R.eq 3 12 = false → R.eq 10 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm9878; let u1 := hm10006; let u2 := hm10026; hr9981 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c10184 : R.eq 5 19 = false → R.eq 5 27 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9874; let u1 := hm9923; let u2 := hm9993; hr9984 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10227 : R.eq 1 11 = false → R.eq 10 17 = false → R.eq 11 17 = false → False := fun a0 a1 a2 => let u0 := hm9830; let u1 := hm9854; let u2 := hm10080; hr10039 (R.symmF u1) (R.symmF a1) (R.symmF a2) u2 a0 u0
  have c10242 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9875; let u1 := hm10028; let u2 := hm10081; hr10057 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10256 : R.eq 0 14 = false → R.eq 2 10 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm9897; let u1 := hm9948; let u2 := hm10028; hr10073 (R.symmF u2) a1 a2 u1 a0 u0
  have c10268 : R.eq 0 12 = false → R.eq 0 13 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm9976; let u1 := hm9982; let u2 := hm10028; hr10091 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10272 : R.eq 2 27 = false → R.eq 7 17 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm9875; let u2 := hm10081; hr10096 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c10276 : R.eq 1 20 = false → R.eq 1 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9911; let u1 := hm9960; let u2 := hm9972; hr10102 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10279 : R.eq 6 27 = false → R.eq 10 19 = false → R.eq 10 27 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9923; let u2 := hm9935; hr10106 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10288 : R.eq 8 27 = true → R.eq 12 27 = false → False := fun a0 a1 => let u0 := hm9884; let u1 := hm9899; let u2 := hm9948; let u3 := hm9967; let u4 := hm9972; let u5 := hm9979; let u6 := hm9982; let u7 := hm10021; let u8 := hm10069; let u9 := hm10080; let u10 := hm10081; let u11 := hm10089; let u12 := R.transF1 (R.symm 8 27 a0) (R.symmF u8); let u13 := R.transF1 (R.symm 8 27 a0) u0; let u14 := of_f (fun u_h => c10276 u_h u13 a1); let u15 := R.transF1 (R.symm 8 27 a0) u1; let u16 := R.transF1 (R.symm 8 27 a0) u3; let u17 := R.transF1 (R.symm 1 20 u14) (R.symmF u9); let u18 := R.transF2 (R.symm 1 20 u14) (R.symmF u5); let u19 := of_f (fun u_h => c10141 u_h u15 a1); let u20 := of_f (fun u_h => c10272 u15 u_h u16); let u21 := R.transF2 (R.symm 2 20 u19) (R.symmF u17); let u22 := R.transF2 (R.symm 2 20 u19) (R.symmF u11); let u23 := R.transF1 (R.symm 7 17 u20) (R.symmF u7); let u24 := of_f (fun u_h => c10256 u_h u21 u22); let u25 := R.transF2 (R.symm 0 14 u24) u12; let u26 := of_f (fun u_h => c10242 u_h u25 u15); let u27 := R.transF1 (R.symm 0 17 u26) (R.symmF u2); c10227 u18 u27 u23
  have c10289 : R.eq 12 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9884; let u1 := hm9897; let u2 := hm9972; let u3 := hm9993; let u4 := hm10003; let u5 := hm10006; let u6 := hm10014; let u7 := hm10026; let u8 := hm10046; let u9 := hm10049; let u10 := hm10069; let u11 := hm10080; let u12 := hm10089; let u13 := hm10093; let u14 := hm10100; let u15 := of_t (fun u_h => c10288 u_h a0); let u16 := R.symm 20 8 (r4_4 hr9932 (R.symmF u2) (R.symmF a1) (R.symmF u15) (R.symmF u12) (R.symmF u10)); let u17 := R.transF1 (R.symm 8 20 u16) u0; let u18 := R.transF1 (R.symm 8 20 u16) u3; let u19 := of_f (fun u_h => c10276 u17 u_h a0); let u20 := of_f (fun u_h => c10170 u18 u_h a0); let u21 := R.transF1 (R.symm 5 27 u20) u4; let u22 := R.transF1 (R.symm 1 27 u19) (R.symmF u11); let u23 := R.transF1 (R.symm 5 27 u20) (R.symmF u9); let u24 := R.symm 18 14 (r4_4 hr9898 (R.symmF u13) (R.symmF u23) (R.symmF a1) (R.symmF u8) u6); let u25 := R.transF1 (R.symm 14 18 u24) u1; hr9946 (R.symmF u13) (R.symmF u21) (R.symmF u22) (R.symmF u7) (R.symmF u25) u5
  have c10290 : R.eq 14 27 = false → False := fun a0 => let u0 := hm9840; let u1 := hm9854; let u2 := hm9875; let u3 := hm9878; let u4 := hm9897; let u5 := hm9922; let u6 := hm9948; let u7 := hm9960; let u8 := hm9966; let u9 := hm9976; let u10 := hm9982; let u11 := hm10006; let u12 := hm10014; let u13 := hm10026; let u14 := hm10046; let u15 := hm10049; let u16 := hm10061; let u17 := hm10080; let u18 := hm10081; let u19 := hm10093; let u20 := hm10100; let u21 := of_f (fun u_h => c10289 u_h a0); let u22 := R.transF1 (R.symm 12 27 u21) u7; let u23 := R.transF1 (R.symm 12 27 u21) u3; let u24 := R.transF1 (R.symm 12 27 u21) u10; let u25 := R.transF2 (R.symm 12 27 u21) (R.symmF u19); let u26 := R.transF1 (R.symm 12 27 u21) (R.symmF u9); let u27 := R.transF1 (R.symm 12 27 u21) u20; let u28 := R.symm 17 10 (r4_4 hr9846 (R.symmF u18) (R.symmF u22) (R.symmF u23) (R.symmF u1) u17); let u29 := R.symm 18 14 (r4_4 hr9898 (R.symmF u19) (R.symmF u26) (R.symmF a0) (R.symmF u14) u12); let u30 := R.symm 17 13 (r4_4 hr9873 (R.symmF u18) (R.symmF u27) (R.symmF u26) (R.symmF u8) u15); let u31 := R.transF1 (R.symm 10 17 u28) u6; let u32 := R.transF1 (R.symm 14 18 u29) u4; let u33 := R.transF1 u29 u0; let u34 := R.transF1 u30 u31; let u35 := R.transF1 u30 u2; let u36 := of_f (fun u_h => c10242 u31 u_h u24); let u37 := of_f (fun u_h => c10182 u_h u32 u25); let u38 := of_f (fun u_h => c10268 u_h u34 u35); let u39 := R.transF2 (R.symm 0 27 u36) (R.symmF a0); let u40 := R.transF1 (R.symm 3 12 u37) (R.symmF u16); let u41 := R.transF2 (R.symm 0 12 u38) (R.symmF u40); c10146 u41 u39 u33
  exact let u0 := hm9832; let u1 := hm9856; let u2 := hm9897; let u3 := hm9923; let u4 := hm9990; let u5 := hm9993; let u6 := hm10003; let u7 := hm10006; let u8 := hm10014; let u9 := hm10049; let u10 := hm10051; let u11 := hm10061; let u12 := hm10069; let u13 := of_f (fun u_h => c10290 u_h); let u14 := R.transF1 (R.symm 14 27 u13) u1; let u15 := R.transF1 (R.symm 14 27 u13) u2; let u16 := R.transF1 (R.symm 14 27 u13) u8; let u17 := R.transF1 (R.symm 14 27 u13) u0; let u18 := R.transF1 (R.symm 14 27 u13) u12; let u19 := of_f (fun u_h => c10279 u14 u_h u15); let u20 := R.symm 19 13 (r4_4 hr9835 (R.symmF u3) (R.symmF u17) (R.symmF u16) (R.symmF u4) u10); let u21 := R.transF1 (R.symm 10 19 u19) u7; let u22 := R.transF1 (R.symm 13 19 u20) u9; let u23 := R.symm 27 3 (r4_2 hr9852 (R.symmF u3) (R.symmF u17) (R.symmF u4) (R.symmF u21) (R.symmF u11)); let u24 := of_f (fun u_h => c10184 u22 u_h u18); R.transC u23 (R.symm 5 27 u24) u6

theorem bad24_140 : ¬ PathGood 2 4 (codeToTourney 8 9378) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 9378 c
  have hm9870 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9872 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm9875 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm9832 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9931 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9977 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9874 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10029 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10064 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9868 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm9922 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm10135 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm9893 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9948 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9968 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm10010 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9942 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm9984 : R.eq 7 16 = false := R.symmF (hm2_of hnomono 6 1 4 rfl)
  have hm10035 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm9829 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm9958 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm9837 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm9964 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm9839 : R.eq 7 9 = false := hm2_of hnomono 1 4 3 rfl
  have hm9895 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm9908 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9909 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm9924 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9932 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm9954 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm9993 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm10015 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm10063 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm10079 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm10087 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm9841 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm9916 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9929 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9945 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm9961 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9978 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10105 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm10117 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm9953 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm9992 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm10003 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm10048 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm10115 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hr9898 : R.eq 27 16 = false → R.eq 27 0 = false → R.eq 27 1 = false → R.eq 16 0 = false → R.eq 16 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 7 6 1 0 2 rfl
  have hr9904 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr9906 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9914 : R.eq 27 17 = false → R.eq 27 5 = false → R.eq 27 4 = false → R.eq 17 5 = false → R.eq 17 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 7 6 2 3 1 rfl
  have hr9936 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 7 6 5 4 2 rfl
  have hr9991 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 3 = false → R.eq 19 9 = false → R.eq 19 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 7 6 4 3 0 rfl
  have hr10033 : R.eq 16 7 = false → R.eq 16 8 = false → R.eq 16 5 = false → R.eq 7 8 = false → R.eq 7 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 1 4 2 3 rfl
  have hr10044 : R.eq 10 11 = false → R.eq 10 7 = false → R.eq 10 8 = false → R.eq 11 7 = false → R.eq 11 8 = false → R.eq 7 8 = false → False := hr4_of hnorain 0 5 1 4 2 rfl
  have hr10049 : R.eq 13 11 = false → R.eq 13 7 = false → R.eq 13 8 = false → R.eq 11 7 = false → R.eq 11 8 = false → R.eq 7 8 = false → False := hr4_of hnorain 3 5 1 4 2 rfl
  have hr10067 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have hr9899 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 7 = false → R.eq 17 2 = false → R.eq 17 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 7 6 2 1 4 rfl
  have hr9831 : R.eq 17 5 = false → R.eq 17 4 = false → R.eq 17 0 = false → R.eq 5 4 = false → R.eq 5 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 2 3 1 0 rfl
  have hr9903 : R.eq 27 19 = false → R.eq 27 6 = false → R.eq 27 10 = false → R.eq 19 6 = false → R.eq 19 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 7 6 4 0 5 rfl
  have hr9885 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 7 = false → R.eq 12 2 = false → R.eq 12 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 6 5 2 1 4 rfl
  have hr9861 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 10 = false → R.eq 18 3 = false → R.eq 18 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 7 6 3 0 5 rfl
  have hr9873 : R.eq 27 19 = false → R.eq 27 8 = false → R.eq 27 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 7 6 4 2 3 rfl
  have c10164 : R.eq 0 27 = false → R.eq 1 16 = false → R.eq 1 27 = false → False := fun a0 a1 a2 => let u0 := hm9870; let u1 := hm9872; let u2 := hm9875; hr9898 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10167 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9931; let u2 := hm9977; hr9904 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10169 : R.eq 0 20 = false → R.eq 0 27 = false → R.eq 11 27 = false → False := fun a0 a1 a2 => let u0 := hm9874; let u1 := hm10029; let u2 := hm10064; hr9906 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10174 : R.eq 4 17 = false → R.eq 4 27 = false → R.eq 5 27 = false → False := fun a0 a1 a2 => let u0 := hm9868; let u1 := hm9922; let u2 := hm10135; hr9914 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10185 : R.eq 8 20 = false → R.eq 8 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9893; let u1 := hm9977; let u2 := hm10029; hr9936 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10220 : R.eq 3 19 = false → R.eq 3 27 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9948; let u1 := hm9968; let u2 := hm10010; hr9991 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10253 : R.eq 5 7 = false → R.eq 5 16 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm9942; let u1 := hm9984; let u2 := hm10035; hr10033 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c10263 : R.eq 7 10 = false → R.eq 8 10 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm9829; let u1 := hm9942; let u2 := hm9958; hr10044 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c10267 : R.eq 7 13 = false → R.eq 8 11 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9837; let u1 := hm9942; let u2 := hm9958; hr10049 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10281 : R.eq 9 27 = false → R.eq 13 19 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9948; let u1 := hm9964; let u2 := hm10010; hr10067 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10346 : R.eq 8 27 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9829; let u1 := hm9839; let u2 := hm9868; let u3 := hm9870; let u4 := hm9872; let u5 := hm9895; let u6 := hm9908; let u7 := hm9909; let u8 := hm9922; let u9 := hm9924; let u10 := hm9931; let u11 := hm9932; let u12 := hm9942; let u13 := hm9954; let u14 := hm9977; let u15 := hm9993; let u16 := hm10010; let u17 := hm10015; let u18 := hm10029; let u19 := hm10035; let u20 := hm10063; let u21 := hm10064; let u22 := hm10079; let u23 := hm10087; let u24 := hm10135; let u25 := R.transF1 (R.symm 8 27 a0) u9; let u26 := R.transF1 (R.symm 8 27 a0) u12; let u27 := R.transF1 (R.symm 8 27 a0) u19; let u28 := R.transF2 (R.symm 8 27 a0) (R.symmF u3); let u29 := R.symm 17 7 (r4_4 hr9899 (R.symmF u24) (R.symmF u25) (R.symmF u26) (R.symmF u22) u7); let u30 := R.transF1 (R.symm 7 17 u29) (R.symmF u1); let u31 := R.transF1 u29 u2; let u32 := R.transF1 (R.symm 7 17 u29) u11; let u33 := of_f (fun u_h => c10253 u31 u_h u28); let u34 := of_f (fun u_h => c10174 u32 u_h u27); let u35 := R.transF1 u33 u4; let u36 := R.transF1 (R.symm 5 16 u33) u5; let u37 := R.transF1 (R.symm 4 27 u34) u6; let u38 := R.transF2 (R.symm 4 27 u34) (R.symmF u18); let u39 := R.transF2 (R.symm 4 27 u34) (R.symmF a1); let u40 := R.transF1 (R.symm 4 27 u34) (R.symmF u10); let u41 := R.symm 17 0 (r4_2 hr9831 (R.symmF u2) (R.symmF u32) (R.symmF u8) (R.symmF u35) (R.symmF u6)); let u42 := of_f (fun u_h => c10164 u37 u36 u_h); let u43 := of_f (fun u_h => c10167 u39 u38 u_h); let u44 := R.transF2 (R.symm 0 17 u41) (R.symmF u30); let u45 := R.transF1 (R.symm 1 27 u42) (R.symmF u20); let u46 := of_f (fun u_h => c10220 u_h u45 u40); let u47 := R.transF1 (R.symm 3 19 u46) (R.symmF u13); let u48 := R.transF1 (R.symm 1 27 u42) (R.symmF u23); let u49 := R.symm 27 10 (r4_2 hr9903 (R.symmF u16) (R.symmF u48) (R.symmF u17) (R.symmF u47) u15); let u50 := R.transF1 (R.symm 9 20 u43) u44; let u51 := R.transF1 (R.symm 10 27 u49) (R.symmF u0); c10169 u50 u37 u51
  have c10347 : R.eq 8 27 = false → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9841; let u1 := hm9874; let u2 := hm9909; let u3 := hm9916; let u4 := hm9924; let u5 := hm9929; let u6 := hm9942; let u7 := hm9945; let u8 := hm9954; let u9 := hm9961; let u10 := hm9968; let u11 := hm9977; let u12 := hm9978; let u13 := hm10029; let u14 := hm10105; let u15 := hm10117; let u16 := of_f (fun u_h => c10185 u_h a0 a1); let u17 := R.transF1 (R.symm 8 20 u16) u4; let u18 := R.transF2 (R.symm 8 20 u16) (R.symmF u1); let u19 := R.transF1 (R.symm 8 20 u16) u6; let u20 := R.symm 12 7 (r4_4 hr9885 (R.symmF u5) (R.symmF u17) (R.symmF u19) (R.symmF u7) u2); let u21 := R.transF2 (R.symm 7 12 u20) u14; let u22 := R.transF2 (R.symm 7 12 u20) (R.symmF u0); let u23 := of_f (fun u_h => c10267 u21 u18 u_h); let u24 := of_f (fun u_h => c10263 u22 u_h u18); let u25 := R.transF2 u23 a0; let u26 := R.transF2 u23 u3; let u27 := R.transF2 (R.symm 8 13 u23) u9; let u28 := R.transF2 u24 a0; let u29 := R.transF2 u24 u27; let u30 := of_f (fun u_h => c10281 u_h u26 u25); let u31 := R.symm 27 3 (r4_1 hr9861 (R.symmF u12) (R.symmF u28) (R.symmF u15) (R.symmF u29) u8); R.transC u31 (R.symm 9 27 u30) u10
  have c10348 : R.eq 14 27 = false → False := fun a0 => let u0 := of_t (fun u_h => c10346 u_h a0); c10347 u0 a0
  exact let u0 := hm9832; let u1 := hm9893; let u2 := hm9916; let u3 := hm9953; let u4 := hm9954; let u5 := hm9992; let u6 := hm9993; let u7 := hm10003; let u8 := hm10010; let u9 := hm10015; let u10 := hm10035; let u11 := hm10048; let u12 := hm10115; let u13 := of_f (fun u_h => c10348 u_h); let u14 := R.transF1 (R.symm 14 27 u13) u5; let u15 := R.transF1 (R.symm 14 27 u13) u7; let u16 := R.transF1 (R.symm 14 27 u13) u12; let u17 := R.transF1 (R.symm 14 27 u13) u0; let u18 := R.transF1 (R.symm 14 27 u13) u1; let u19 := R.symm 19 10 (r4_4 hr9903 (R.symmF u8) (R.symmF u14) (R.symmF u15) (R.symmF u9) u6); let u20 := of_f (fun u_h => c10281 u17 u_h u16); let u21 := R.transF1 (R.symm 10 19 u19) u4; let u22 := R.transF1 (R.symm 13 19 u20) u11; let u23 := of_f (fun u_h => c10220 u21 u_h u17); let u24 := R.symm 27 5 (r4_2 hr9873 (R.symmF u8) (R.symmF u18) (R.symmF u2) (R.symmF u22) (R.symmF u10)); R.transC u23 (R.symm 5 27 u24) u3

theorem bad24_141 : ¬ PathGood 2 4 (codeToTourney 8 8477) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 8477 c
  have hm9832 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm9894 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm9943 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm9991 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10033 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9833 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm9851 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm10037 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm9857 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9988 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm10083 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9853 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm10005 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm10094 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm10023 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm9834 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9880 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm9888 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9860 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm10077 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm9897 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9934 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9846 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm9947 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm9970 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10080 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9912 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9936 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm9967 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm10015 : R.eq 4 13 = false := hm2_of hnomono 1 3 5 rfl
  have hm9962 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm10100 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm10070 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm9974 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9986 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm10020 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm10035 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9874 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9887 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm9913 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm9919 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm9971 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9976 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm9996 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm10011 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm9973 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hr9875 : R.eq 11 2 = false → R.eq 11 8 = false → R.eq 11 9 = false → R.eq 2 8 = false → R.eq 2 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 5 1 2 4 3 rfl
  have hr9879 : R.eq 26 12 = false → R.eq 26 8 = false → R.eq 26 9 = false → R.eq 12 8 = false → R.eq 12 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 7 5 2 4 3 rfl
  have hr9890 : R.eq 16 2 = false → R.eq 16 8 = false → R.eq 16 9 = false → R.eq 2 8 = false → R.eq 2 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 6 1 2 4 3 rfl
  have hr9898 : R.eq 9 13 = false → R.eq 9 11 = false → R.eq 9 2 = false → R.eq 13 11 = false → R.eq 13 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 4 3 5 1 2 rfl
  have hr9906 : R.eq 27 18 = false → R.eq 27 5 = false → R.eq 27 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 7 6 3 2 4 rfl
  have hr9917 : R.eq 13 14 = false → R.eq 13 7 = false → R.eq 13 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 3 5 4 1 2 rfl
  have hr9924 : R.eq 0 2 = false → R.eq 0 8 = false → R.eq 0 9 = false → R.eq 2 8 = false → R.eq 2 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 0 1 2 4 3 rfl
  have hr9927 : R.eq 26 14 = false → R.eq 26 9 = false → R.eq 26 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 7 5 4 3 2 rfl
  have hr9945 : R.eq 14 6 = false → R.eq 14 0 = false → R.eq 14 2 = false → R.eq 6 0 = false → R.eq 6 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 5 4 0 1 2 rfl
  have hr9960 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 7 6 4 1 2 rfl
  have hr10014 : R.eq 14 6 = false → R.eq 14 0 = false → R.eq 14 4 = false → R.eq 6 0 = false → R.eq 6 4 = false → R.eq 0 4 = false → False := hr4_of hnorain 5 4 0 1 3 rfl
  have hr10025 : R.eq 19 6 = false → R.eq 19 0 = false → R.eq 19 4 = false → R.eq 6 0 = false → R.eq 6 4 = false → R.eq 0 4 = false → False := hr4_of hnorain 6 4 0 1 3 rfl
  have hr10026 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr10028 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 5 4 1 2 rfl
  have hr10031 : R.eq 27 20 = false → R.eq 27 12 = false → R.eq 27 8 = false → R.eq 20 12 = false → R.eq 20 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 7 6 5 2 4 rfl
  have hr10047 : R.eq 8 7 = false → R.eq 8 4 = false → R.eq 8 13 = false → R.eq 7 4 = false → R.eq 7 13 = false → R.eq 4 13 = false → False := hr4_of hnorain 2 4 1 3 5 rfl
  have hr10057 : R.eq 26 12 = false → R.eq 26 1 = false → R.eq 26 3 = false → R.eq 12 1 = false → R.eq 12 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 7 5 2 0 3 rfl
  have hr10058 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have hr10105 : R.eq 20 12 = false → R.eq 20 8 = false → R.eq 20 7 = false → R.eq 12 8 = false → R.eq 12 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 6 5 2 4 1 rfl
  have hr9893 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 7 6 3 5 4 rfl
  have hr9856 : R.eq 20 12 = false → R.eq 20 8 = false → R.eq 20 6 = false → R.eq 12 8 = false → R.eq 12 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 6 5 2 4 0 rfl
  have hr9882 : R.eq 11 4 = false → R.eq 11 5 = false → R.eq 11 8 = false → R.eq 4 5 = false → R.eq 4 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 5 1 3 2 4 rfl
  have hr9840 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have c10117 : R.eq 2 9 = false → R.eq 8 11 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9894; let u2 := hm9943; hr9875 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c10118 : R.eq 8 26 = false → R.eq 9 12 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9991; let u2 := hm10033; hr9879 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10123 : R.eq 2 9 = false → R.eq 8 16 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9833; let u2 := hm9894; hr9890 (R.symmF u1) (R.symmF a1) (R.symmF a2) u2 a0 u0
  have c10126 : R.eq 2 9 = false → R.eq 2 13 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm9851; let u1 := hm9943; let u2 := hm10037; hr9898 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c10132 : R.eq 5 27 = false → R.eq 8 18 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9857; let u1 := hm9988; let u2 := hm10083; hr9906 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10138 : R.eq 2 13 = false → R.eq 2 14 = false → R.eq 7 13 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm10005; let u2 := hm10094; hr9917 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10142 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm9832; let u1 := hm9894; let u2 := hm10023; hr9924 u2 a0 a1 u1 a2 u0
  have c10145 : R.eq 5 14 = false → R.eq 5 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9880; let u2 := hm9888; hr9927 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10156 : R.eq 0 14 = false → R.eq 2 6 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm9860; let u1 := hm10023; let u2 := hm10077; hr9945 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10165 : R.eq 2 19 = false → R.eq 2 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm9897; let u2 := hm9934; hr9960 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c10200 : R.eq 0 14 = false → R.eq 4 6 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9860; let u2 := hm10077; hr10014 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10207 : R.eq 0 19 = false → R.eq 4 6 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm9846; let u1 := hm9947; let u2 := hm10077; hr10025 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10208 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9970; let u2 := hm10080; hr10026 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10209 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm9853; let u1 := hm10080; let u2 := hm10094; hr10028 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10212 : R.eq 8 20 = false → R.eq 8 27 = false → R.eq 12 27 = false → False := fun a0 a1 a2 => let u0 := hm9912; let u1 := hm9970; let u2 := hm10033; hr10031 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10225 : R.eq 4 8 = false → R.eq 7 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9936; let u1 := hm9967; let u2 := hm10015; hr10047 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c10233 : R.eq 1 26 = false → R.eq 3 12 = false → R.eq 3 26 = false → False := fun a0 a1 a2 => let u0 := hm9962; let u1 := hm9991; let u2 := hm10100; hr10057 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c10234 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9880; let u2 := hm10070; hr10058 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10271 : R.eq 7 12 = false → R.eq 7 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm9912; let u1 := hm9967; let u2 := hm10033; hr10105 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10276 : R.eq 9 27 = false → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9832; let u1 := hm9851; let u2 := hm9853; let u3 := hm9888; let u4 := hm9894; let u5 := hm9943; let u6 := hm9967; let u7 := hm9974; let u8 := hm9986; let u9 := hm9991; let u10 := hm10020; let u11 := hm10033; let u12 := hm10037; let u13 := hm10080; let u14 := R.transF1 (R.symm 26 27 a1) u3; let u15 := R.transF1 (R.symm 26 27 a1) u9; let u16 := of_f (fun u_h => c10208 u_h a0 u14); let u17 := R.transF1 (R.symm 9 20 u16) u0; let u18 := R.transF2 (R.symm 9 20 u16) (R.symmF u7); let u19 := of_f (fun u_h => c10212 u17 u_h u15); let u20 := R.transF1 (R.symm 8 27 u19) u4; let u21 := R.transF1 (R.symm 8 27 u19) u6; let u22 := of_f (fun u_h => c10165 u_h u20 u21); let u23 := R.transF2 (R.symm 2 19 u22) (R.symmF u8); let u24 := of_f (fun u_h => c10126 u23 u_h u18); let u25 := of_f (fun u_h => c10117 u23 u_h u18); let u26 := R.transF1 (R.symm 2 13 u24) (R.symmF u2); let u27 := R.transF2 (R.symm 8 11 u25) u1; let u28 := R.transF1 u25 u10; c10225 u28 u26 u27
  have c10277 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9832; let u1 := hm9880; let u2 := hm9888; let u3 := hm9988; let u4 := hm9991; let u5 := hm10005; let u6 := hm10033; let u7 := hm10035; let u8 := hm10037; let u9 := hm10080; let u10 := hm10083; let u11 := of_f (fun u_h => c10276 u_h a0); let u12 := R.transF1 (R.symm 9 27 u11) (R.symmF u8); let u13 := R.transF1 (R.symm 9 27 u11) u0; let u14 := R.transF1 (R.symm 9 27 u11) u1; let u15 := of_f (fun u_h => c10132 u14 u_h u13); let u16 := R.transF1 (R.symm 26 27 a0) u2; let u17 := R.symm 18 14 (r4_4 hr9893 (R.symmF u10) (R.symmF u12) (R.symmF u16) (R.symmF u7) u5); let u18 := R.transF2 u17 u9; let u19 := R.transF2 (R.symm 8 18 u15) u18; let u20 := R.transF1 (R.symm 26 27 a0) u4; c10212 u19 u13 u20
  have c10278 : R.eq 9 27 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9832; let u1 := hm9853; let u2 := hm9857; let u3 := hm9874; let u4 := hm9880; let u5 := hm9887; let u6 := hm9888; let u7 := hm9894; let u8 := hm9912; let u9 := hm9913; let u10 := hm9919; let u11 := hm9943; let u12 := hm9962; let u13 := hm9970; let u14 := hm9971; let u15 := hm9976; let u16 := hm9988; let u17 := hm9991; let u18 := hm9996; let u19 := hm10005; let u20 := hm10011; let u21 := hm10020; let u22 := hm10023; let u23 := hm10033; let u24 := hm10035; let u25 := hm10037; let u26 := hm10070; let u27 := hm10077; let u28 := hm10080; let u29 := hm10083; let u30 := hm10100; let u31 := of_t (fun u_h => c10277 u_h); let u32 := R.transF2 (R.symm 9 27 a0) (R.symmF u14); let u33 := R.transF2 (R.symm 9 27 a0) (R.symmF u13); let u34 := R.transF2 (R.symm 9 27 a0) (R.symmF u31); let u35 := R.transF1 (R.symm 9 27 a0) (R.symmF u25); let u36 := R.transF1 (R.symm 9 27 a0) u0; let u37 := R.transF1 (R.symm 9 27 a0) u4; let u38 := R.symm 18 14 (r4_4 hr9893 (R.symmF u29) (R.symmF u35) (R.symmF a1) (R.symmF u24) u19); let u39 := of_f (fun u_h => c10132 u37 u_h u36); let u40 := R.transF2 u38 u6; let u41 := R.transF2 u38 u28; let u42 := R.transF1 u38 u2; let u43 := R.transF2 (R.symm 8 18 u39) u40; let u44 := R.transF2 (R.symm 8 18 u39) u41; let u45 := R.trans 8 18 14 u39 (R.symm 14 18 u38); let u46 := R.transF2 (R.symm 8 18 u39) (R.symmF u24); let u47 := of_f (fun u_h => c10145 u42 u_h u34); let u48 := of_f (fun u_h => c10118 u43 u_h u34); let u49 := R.transF1 (R.symm 8 14 u45) u7; let u50 := R.transF1 (R.symm 5 26 u47) u26; let u51 := R.transF1 (R.symm 5 26 u47) u18; let u52 := R.transF2 (R.symm 5 26 u47) (R.symmF u3); let u53 := R.transF1 u48 u12; let u54 := of_f (fun u_h => c10233 u50 u_h u51); let u55 := of_f (fun u_h => c10234 u53 u_h u42); let u56 := R.transF1 (R.symm 3 12 u54) (R.symmF u10); let u57 := R.transF1 (R.symm 1 14 u55) u15; let u58 := R.symm 20 6 (r4_2 hr9856 (R.symmF u8) (R.symmF u44) (R.symmF u23) (R.symmF u56) (R.symmF u20)); let u59 := of_f (fun u_h => c10156 u57 u_h u49); let u60 := R.trans 2 6 20 u59 u58; let u61 := R.transF2 (R.symm 2 20 u60) (R.symmF u33); let u62 := of_f (fun u_h => c10123 u61 u_h u32); let u63 := R.transF1 u62 u9; let u64 := of_f (fun u_h => c10225 u63 u_h u46); let u65 := R.symm 11 8 (r4_2 hr9882 (R.symmF u21) (R.symmF u52) u5 u63 u16); let u66 := R.transF1 (R.symm 7 13 u64) u1; let u67 := R.transF1 (R.symm 8 11 u65) (R.symmF u0); c10126 u61 u66 u67
  have c10280 : R.eq 2 14 = true → R.eq 9 11 = false → False := fun a0 a1 => let u0 := hm9834; let u1 := hm9943; let u2 := hm10005; let u3 := hm10037; let u4 := R.transF2 (R.symm 2 14 a0) (R.symmF u2); let u5 := of_f (fun u_h => c10126 u_h u4 a1); R.transC (R.symm 2 9 u5) a0 u0
  have c10281 : R.eq 2 9 = false → R.eq 9 11 = false → False := fun a0 a1 => let u0 := hm9851; let u1 := hm9853; let u2 := hm9894; let u3 := hm9943; let u4 := hm10020; let u5 := hm10037; let u6 := of_f (fun u_h => c10117 a0 u_h a1); let u7 := of_f (fun u_h => c10126 a0 u_h a1); let u8 := R.transF2 (R.symm 8 11 u6) u0; let u9 := R.transF1 u6 u4; let u10 := R.transF1 (R.symm 2 13 u7) (R.symmF u1); c10225 u9 u10 u8
  have c10282 : R.eq 9 20 = true → False := fun a0 => let u0 := hm9832; let u1 := hm9897; let u2 := hm9934; let u3 := hm9970; let u4 := hm9973; let u5 := hm9974; let u6 := hm9986; let u7 := hm10005; let u8 := hm10037; let u9 := hm10094; let u10 := R.transF2 (R.symm 9 20 a0) u3; let u11 := R.transF1 (R.symm 9 20 a0) u0; let u12 := R.transF2 (R.symm 9 20 a0) (R.symmF u5); let u13 := of_f (fun u_h => c10281 u_h u12); let u14 := of_t (fun u_h => c10280 u_h u12); let u15 := R.transF2 (R.symm 2 9 u13) u8; let u16 := of_f (fun u_h => c10138 u15 u14 u_h); let u17 := R.transF2 u16 u1; let u18 := R.symm 27 13 (r4_2 hr9840 (R.symmF u2) (R.symmF u10) (R.symmF u6) (R.symmF u17) u8); let u19 := R.trans 7 13 27 u16 u18; let u20 := R.transF2 (R.symm 7 27 u19) (R.symmF u3); let u21 := R.transF2 (R.symm 7 13 u16) (R.symmF u4); c10271 u21 u20 u11
  have c10283 : R.eq 9 11 = false → False := fun a0 => let u0 := hm9897; let u1 := hm9934; let u2 := hm9970; let u3 := hm9986; let u4 := hm10005; let u5 := hm10037; let u6 := hm10080; let u7 := hm10094; let u8 := of_t (fun u_h => c10282 u_h); let u9 := of_f (fun u_h => c10281 u_h a0); let u10 := of_t (fun u_h => c10280 u_h a0); let u11 := R.transF2 (R.symm 2 9 u9) u8; let u12 := R.transF2 (R.symm 2 9 u9) u3; let u13 := R.transF2 (R.symm 2 9 u9) u5; let u14 := of_f (fun u_h => c10209 u10 u11 u_h); let u15 := of_f (fun u_h => c10138 u13 u10 u_h); let u16 := R.transF2 (R.symm 7 20 u14) u2; let u17 := R.transF2 u15 u16; let u18 := R.transF2 u15 u0; let u19 := of_f (fun u_h => c10165 u12 u_h u16); let u20 := R.symm 27 9 (r4_1 hr9840 (R.symmF u1) (R.symmF u17) (R.symmF u3) (R.symmF u18) u5); let u21 := R.transF1 (R.symm 2 27 u19) (R.symmF u10); c10278 u20 u21
  exact let u0 := hm9832; let u1 := hm9834; let u2 := hm9846; let u3 := hm9880; let u4 := hm9887; let u5 := hm9894; let u6 := hm9913; let u7 := hm9934; let u8 := hm9943; let u9 := hm9971; let u10 := hm9986; let u11 := hm9988; let u12 := hm10011; let u13 := hm10020; let u14 := hm10023; let u15 := hm10077; let u16 := hm10080; let u17 := of_t (fun u_h => c10282 u_h); let u18 := of_f (fun u_h => c10283 u_h); let u19 := R.transF1 (R.symm 9 11 u18) u0; let u20 := R.transF1 u18 u8; let u21 := R.transF1 (R.symm 9 11 u18) u3; let u22 := r4_4 hr9882 (R.symmF u13) (R.symmF u21) (R.symmF u19) u4 u11; let u23 := R.transF1 (R.symm 4 8 u22) u2; let u24 := R.transF2 (R.symm 4 8 u22) (R.symmF u12); let u25 := R.transF2 u22 u6; let u26 := of_f (fun u_h => c10142 u23 u_h u20); let u27 := of_f (fun u_h => c10123 u20 u25 u_h); let u28 := R.transF2 (R.symm 0 9 u26) u10; let u29 := R.transF2 (R.symm 0 9 u26) u1; let u30 := R.transF2 (R.symm 9 16 u27) u9; let u31 := of_f (fun u_h => c10207 u28 u24 u_h); let u32 := of_f (fun u_h => c10200 u29 u24 u_h); let u33 := of_f (fun u_h => c10208 u17 u30 u_h); let u34 := R.transF2 (R.symm 4 19 u31) u7; R.transC u32 u33 u34

theorem bad24_142 : ¬ PathGood 2 4 (codeToTourney 8 8503) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 8503 c
  have hm9833 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm10037 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm10052 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm10008 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10046 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm9834 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm9899 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm9988 : R.eq 16 27 = false := R.symmF (hm2_of hnomono 7 6 1 rfl)
  have hm9848 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm10022 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm10089 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm9852 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm9862 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm9909 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm10015 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm9885 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm10083 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm9838 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm10060 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm10090 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm10047 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm9892 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm9987 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm9941 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm9983 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm10026 : R.eq 4 13 = false := hm2_of hnomono 1 3 5 rfl
  have hm10101 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9903 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9939 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9966 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm10081 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm9967 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm10034 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm9919 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm10062 : R.eq 10 26 = false := R.symmF (hm2_of hnomono 7 5 0 rfl)
  have hm9994 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm10012 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm10031 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm10092 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm10096 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm10103 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm10106 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm9854 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm9920 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm9969 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm9990 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm9992 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm10030 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm9954 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm10002 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hr9841 : R.eq 8 9 = false → R.eq 8 13 = false → R.eq 8 10 = false → R.eq 9 13 = false → R.eq 9 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 2 4 3 5 0 rfl
  have hr9884 : R.eq 26 12 = false → R.eq 26 8 = false → R.eq 26 9 = false → R.eq 12 8 = false → R.eq 12 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 7 5 2 4 3 rfl
  have hr9902 : R.eq 27 16 = false → R.eq 27 2 = false → R.eq 27 8 = false → R.eq 16 2 = false → R.eq 16 8 = false → R.eq 2 8 = false → False := hr4_of hnorain 7 6 1 2 4 rfl
  have hr9921 : R.eq 8 6 = false → R.eq 8 0 = false → R.eq 8 4 = false → R.eq 6 0 = false → R.eq 6 4 = false → R.eq 0 4 = false → False := hr4_of hnorain 2 4 0 1 3 rfl
  have hr9950 : R.eq 8 9 = false → R.eq 8 13 = false → R.eq 8 11 = false → R.eq 9 13 = false → R.eq 9 11 = false → R.eq 13 11 = false → False := hr4_of hnorain 2 4 3 5 1 rfl
  have hr9976 : R.eq 13 14 = false → R.eq 13 6 = false → R.eq 13 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 3 5 4 0 2 rfl
  have hr9980 : R.eq 10 1 = false → R.eq 10 8 = false → R.eq 10 9 = false → R.eq 1 8 = false → R.eq 1 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 5 0 2 4 3 rfl
  have hr10000 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr10017 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 13 14 = false → R.eq 13 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 6 3 5 4 0 rfl
  have hr10042 : R.eq 26 14 = false → R.eq 26 9 = false → R.eq 26 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 7 5 4 3 0 rfl
  have hr10043 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 7 6 5 4 3 rfl
  have hr10058 : R.eq 8 7 = false → R.eq 8 4 = false → R.eq 8 13 = false → R.eq 7 4 = false → R.eq 7 13 = false → R.eq 4 13 = false → False := hr4_of hnorain 2 4 1 3 5 rfl
  have hr10067 : R.eq 26 14 = false → R.eq 26 7 = false → R.eq 26 4 = false → R.eq 14 7 = false → R.eq 14 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 7 5 4 1 3 rfl
  have hr10068 : R.eq 27 19 = false → R.eq 27 7 = false → R.eq 27 4 = false → R.eq 19 7 = false → R.eq 19 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 7 6 4 1 3 rfl
  have hr10072 : R.eq 20 10 = false → R.eq 20 1 = false → R.eq 20 5 = false → R.eq 10 1 = false → R.eq 10 5 = false → R.eq 1 5 = false → False := hr4_of hnorain 6 5 0 2 3 rfl
  have hr10080 : R.eq 20 10 = false → R.eq 20 0 = false → R.eq 20 2 = false → R.eq 10 0 = false → R.eq 10 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 6 5 0 1 2 rfl
  have hr9901 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 7 6 3 5 4 rfl
  have hr9930 : R.eq 12 5 = false → R.eq 12 3 = false → R.eq 12 0 = false → R.eq 5 3 = false → R.eq 5 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 2 3 0 1 rfl
  have hr9888 : R.eq 26 10 = false → R.eq 26 0 = false → R.eq 26 2 = false → R.eq 10 0 = false → R.eq 10 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 7 5 0 1 2 rfl
  have hr9916 : R.eq 4 13 = false → R.eq 4 12 = false → R.eq 4 8 = false → R.eq 13 12 = false → R.eq 13 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 1 3 5 2 4 rfl
  have hr9842 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have hr9871 : R.eq 27 18 = false → R.eq 27 3 = false → R.eq 27 0 = false → R.eq 18 3 = false → R.eq 18 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 7 6 3 0 1 rfl
  have c10114 : R.eq 8 10 = false → R.eq 9 10 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm10037; let u2 := hm10052; hr9841 u0 a2 a0 u2 a1 (R.symmF u1)
  have c10122 : R.eq 8 26 = false → R.eq 9 12 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm10008; let u2 := hm10046; hr9884 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10129 : R.eq 2 27 = false → R.eq 8 16 = false → R.eq 8 27 = false → False := fun a0 a1 a2 => let u0 := hm9834; let u1 := hm9899; let u2 := hm9988; hr9902 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c10138 : R.eq 0 8 = false → R.eq 4 6 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm9848; let u1 := hm10022; let u2 := hm10089; hr9921 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c10152 : R.eq 8 11 = false → R.eq 9 11 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9852; let u2 := hm10052; hr9950 u0 a2 a0 u2 a1 (R.symmF u1)
  have c10166 : R.eq 1 13 = false → R.eq 1 14 = false → R.eq 6 13 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm9909; let u2 := hm10015; hr9976 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c10170 : R.eq 1 9 = false → R.eq 8 10 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm9833; let u1 := hm9885; let u2 := hm10083; hr9980 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c10181 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm9838; let u1 := hm10060; let u2 := hm10090; hr10000 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10191 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm9862; let u1 := hm10015; let u2 := hm10047; hr10017 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c10208 : R.eq 3 14 = false → R.eq 3 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9838; let u1 := hm9892; let u2 := hm10060; hr10042 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10209 : R.eq 9 20 = false → R.eq 9 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9838; let u1 := hm9987; let u2 := hm10090; hr10043 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c10219 : R.eq 4 8 = false → R.eq 7 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm9941; let u1 := hm9983; let u2 := hm10026; hr10058 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c10225 : R.eq 4 14 = false → R.eq 4 26 = false → R.eq 7 26 = false → False := fun a0 a1 a2 => let u0 := hm9892; let u1 := hm9941; let u2 := hm10101; hr10067 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10226 : R.eq 4 19 = false → R.eq 4 27 = false → R.eq 7 27 = false → False := fun a0 a1 a2 => let u0 := hm9903; let u1 := hm9939; let u2 := hm9941; hr10068 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10230 : R.eq 1 20 = false → R.eq 5 10 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm9966; let u1 := hm10081; let u2 := hm10083; hr10072 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c10236 : R.eq 0 20 = false → R.eq 2 10 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm9966; let u1 := hm9967; let u2 := hm10034; hr10080 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c10258 : R.eq 9 27 = false → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9838; let u1 := hm9885; let u2 := hm9892; let u3 := hm9919; let u4 := hm9966; let u5 := hm10008; let u6 := hm10015; let u7 := hm10022; let u8 := hm10037; let u9 := hm10046; let u10 := hm10052; let u11 := hm10062; let u12 := hm10083; let u13 := hm10090; let u14 := R.transF1 a1 a0; let u15 := R.transF1 (R.symm 26 27 a1) u2; let u16 := of_f (fun u_h => c10209 u_h a0 u15); let u17 := R.transF2 (R.symm 9 20 u16) (R.symmF u4); let u18 := R.transF2 (R.symm 9 20 u16) (R.symmF u3); let u19 := of_f (fun u_h => c10122 u_h u18 u14); let u20 := R.transF2 (R.symm 8 26 u19) (R.symmF u11); let u21 := of_f (fun u_h => c10114 u20 u17 u_h); let u22 := of_f (fun u_h => c10170 u_h u20 u17); let u23 := R.transF1 (R.symm 8 13 u21) u1; let u24 := R.transF1 (R.symm 8 13 u21) u7; let u25 := R.transF2 (R.symm 1 9 u22) u0; c10166 u23 u25 u24
  have c10259 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9838; let u1 := hm9919; let u2 := hm9967; let u3 := hm9987; let u4 := hm9994; let u5 := hm10008; let u6 := hm10012; let u7 := hm10015; let u8 := hm10031; let u9 := hm10034; let u10 := hm10047; let u11 := hm10052; let u12 := hm10060; let u13 := hm10062; let u14 := hm10081; let u15 := hm10083; let u16 := hm10090; let u17 := hm10092; let u18 := hm10096; let u19 := hm10103; let u20 := hm10106; let u21 := of_f (fun u_h => c10258 u_h a0); let u22 := R.transF2 (R.symm 9 27 u21) (R.symmF u3); let u23 := R.transF1 (R.symm 9 27 u21) (R.symmF u0); let u24 := R.transF1 (R.symm 9 27 u21) (R.symmF u11); let u25 := R.symm 18 14 (r4_4 hr9901 (R.symmF u17) (R.symmF u24) (R.symmF u23) (R.symmF u10) u7); let u26 := R.transF1 u25 u8; let u27 := of_f (fun u_h => c10181 u26 u_h u22); let u28 := R.transF1 (R.symm 3 20 u27) u20; let u29 := R.transF2 (R.symm 3 20 u27) (R.symmF u1); let u30 := R.transF1 (R.symm 3 20 u27) (R.symmF u6); let u31 := of_f (fun u_h => c10230 u28 u_h u30); let u32 := R.transF1 u31 u2; let u33 := R.transF1 (R.symm 5 10 u31) u18; let u34 := R.symm 12 0 (r4_2 hr9930 (R.symmF u19) (R.symmF u29) (R.symmF u6) (R.symmF u32) (R.symmF u4)); let u35 := R.transF1 a0 u3; let u36 := R.transF1 (R.symm 3 20 u27) u4; let u37 := of_f (fun u_h => c10236 u36 u33 u_h); let u38 := R.transF2 (R.symm 0 12 u34) u5; let u39 := R.symm 26 2 (r4_2 hr9888 (R.symmF u13) (R.symmF u38) (R.symmF u2) (R.symmF u33) u9); R.transC (R.symm 2 20 u37) u39 u35
  have c10260 : R.eq 9 27 = true → R.eq 14 27 = false → False := fun a0 a1 => let u0 := hm9833; let u1 := hm9854; let u2 := hm9862; let u3 := hm9919; let u4 := hm9920; let u5 := hm9967; let u6 := hm9969; let u7 := hm9987; let u8 := hm9988; let u9 := hm9994; let u10 := hm10012; let u11 := hm10015; let u12 := hm10022; let u13 := hm10031; let u14 := hm10034; let u15 := hm10046; let u16 := hm10047; let u17 := hm10052; let u18 := hm10060; let u19 := hm10062; let u20 := hm10081; let u21 := hm10083; let u22 := hm10089; let u23 := hm10090; let u24 := hm10092; let u25 := hm10096; let u26 := hm10101; let u27 := hm10103; let u28 := hm10106; let u29 := of_t (fun u_h => c10259 u_h); let u30 := R.transF2 (R.symm 9 27 a0) (R.symmF u29); let u31 := R.transF2 (R.symm 9 27 a0) (R.symmF u7); let u32 := R.transF1 (R.symm 9 27 a0) (R.symmF u17); let u33 := R.transF1 (R.symm 9 27 a0) u0; let u34 := R.symm 18 14 (r4_4 hr9901 (R.symmF u24) (R.symmF u32) (R.symmF a1) (R.symmF u16) u11); let u35 := R.transF1 u34 u13; let u36 := of_f (fun u_h => c10181 u35 u_h u31); let u37 := of_f (fun u_h => c10208 u35 u_h u30); let u38 := R.transF1 (R.symm 3 20 u36) u28; let u39 := R.transF2 (R.symm 3 20 u36) (R.symmF u3); let u40 := R.transF1 (R.symm 3 20 u36) (R.symmF u10); let u41 := R.transF1 (R.symm 3 26 u37) u9; let u42 := R.transF1 (R.symm 3 26 u37) (R.symmF u6); let u43 := of_f (fun u_h => c10230 u38 u_h u40); let u44 := R.transF1 u43 u5; let u45 := R.transF1 (R.symm 5 10 u43) u25; let u46 := R.symm 12 0 (r4_2 hr9930 (R.symmF u27) (R.symmF u39) (R.symmF u10) (R.symmF u44) (R.symmF u9)); let u47 := R.symm 26 2 (r4_2 hr9888 (R.symmF u19) (R.symmF u41) (R.symmF u5) (R.symmF u45) u14); let u48 := R.transF2 (R.symm 0 12 u46) (R.symmF u15); let u49 := R.transF2 (R.symm 2 26 u47) u29; let u50 := R.transF1 (R.symm 2 26 u47) (R.symmF u1); let u51 := of_f (fun u_h => c10225 u_h u42 u50); let u52 := R.transF2 (R.symm 4 14 u51) (R.symmF u2); let u53 := of_f (fun u_h => c10138 u48 u52 u_h); let u54 := of_f (fun u_h => c10129 u49 u_h u33); R.transC u53 u54 u4
  have c10262 : R.eq 8 10 = false → R.eq 9 20 = true → False := fun a0 a1 => let u0 := hm9838; let u1 := hm9885; let u2 := hm9966; let u3 := hm10015; let u4 := hm10022; let u5 := hm10037; let u6 := hm10052; let u7 := hm10083; let u8 := R.transF2 (R.symm 9 20 a1) (R.symmF u2); let u9 := of_f (fun u_h => c10114 a0 u8 u_h); let u10 := of_f (fun u_h => c10170 u_h a0 u8); let u11 := R.transF1 (R.symm 8 13 u9) u1; let u12 := R.transF1 (R.symm 8 13 u9) u4; let u13 := R.transF2 (R.symm 1 9 u10) u0; c10166 u11 u13 u12
  have c10263 : R.eq 9 20 = true → False := fun a0 => let u0 := hm9862; let u1 := hm9919; let u2 := hm9967; let u3 := hm9990; let u4 := hm9992; let u5 := hm10008; let u6 := hm10022; let u7 := hm10026; let u8 := hm10030; let u9 := hm10037; let u10 := hm10046; let u11 := hm10052; let u12 := hm10062; let u13 := hm10089; let u14 := hm10101; let u15 := of_f (fun u_h => c10262 u_h a0); let u16 := R.transF2 (R.symm 9 20 a0) (R.symmF u1); let u17 := R.transF2 (R.symm 9 20 a0) (R.symmF u4); let u18 := R.transF1 u15 u2; let u19 := R.transF2 (R.symm 8 10 u15) u12; let u20 := R.transF2 (R.symm 8 10 u15) u9; let u21 := of_f (fun u_h => c10152 u_h u17 u20); let u22 := of_f (fun u_h => c10122 u19 u16 u_h); let u23 := R.transF1 u21 u8; let u24 := R.transF1 (R.symm 9 26 u22) (R.symmF u11); let u25 := r4_1 hr9916 u7 u23 (R.symmF u3) (R.symmF u20) (R.symmF u10); let u26 := of_f (fun u_h => c10138 u18 u_h u23); let u27 := of_f (fun u_h => c10219 u23 u_h u20); let u28 := R.transF2 (R.symm 4 12 u25) u5; let u29 := R.transF2 (R.symm 4 6 u26) u0; let u30 := R.transF2 (R.symm 7 13 u27) u24; c10225 u29 u28 u30
  have c10264 : R.eq 14 27 = false → False := fun a0 => let u0 := hm10090; let u1 := of_t (fun u_h => c10263 u_h); let u2 := of_t (fun u_h => c10260 u_h a0); c10209 u1 u2 a0
  exact let u0 := hm9838; let u1 := hm9848; let u2 := hm9939; let u3 := hm9954; let u4 := hm9969; let u5 := hm9994; let u6 := hm10002; let u7 := hm10015; let u8 := hm10026; let u9 := hm10031; let u10 := hm10047; let u11 := hm10052; let u12 := hm10089; let u13 := hm10092; let u14 := hm10101; let u15 := of_f (fun u_h => c10264 u_h); let u16 := R.transF2 (R.symm 14 27 u15) (R.symmF u13); let u17 := R.transF1 (R.symm 14 27 u15) u7; let u18 := R.transF1 (R.symm 14 27 u15) u0; let u19 := R.transF1 (R.symm 14 27 u15) u14; let u20 := R.symm 19 13 (r4_4 hr9842 (R.symmF u2) (R.symmF u18) (R.symmF u17) (R.symmF u6) u11); let u21 := R.transF1 u20 u3; let u22 := R.transF1 (R.symm 13 19 u20) u8; let u23 := of_f (fun u_h => c10191 u21 u_h u16); let u24 := of_f (fun u_h => c10226 u22 u_h u19); let u25 := R.transF1 (R.symm 6 18 u23) u12; let u26 := R.transF1 (R.symm 4 27 u24) u1; let u27 := R.transF1 (R.symm 4 27 u24) u4; hr9871 (R.symmF u13) (R.symmF u27) (R.symmF u26) (R.symmF u9) (R.symmF u25) (R.symmF u5)

theorem bad24_143 : ¬ PathGood 2 4 (codeToTourney 8 8396800) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 8 8396800 c
  have hm9844 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm9931 : R.eq 23 27 = false := hm2_of hnomono 2 7 6 rfl
  have hm10047 : R.eq 18 27 = false := R.symmF (hm2_of hnomono 7 6 3 rfl)
  have hm9835 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm9851 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm9920 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm9880 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm10029 : R.eq 5 23 = false := hm2_of hnomono 3 2 7 rfl
  have hm9952 : R.eq 20 27 = false := R.symmF (hm2_of hnomono 7 6 5 rfl)
  have hm10044 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm9890 : R.eq 14 26 = false := R.symmF (hm2_of hnomono 7 5 4 rfl)
  have hm10006 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm10050 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm9876 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm9996 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm10036 : R.eq 17 27 = false := R.symmF (hm2_of hnomono 7 6 2 rfl)
  have hm10008 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm10049 : R.eq 9 25 = false := R.symmF (hm2_of hnomono 7 4 3 rfl)
  have hm10052 : R.eq 23 25 = false := hm2_of hnomono 2 7 4 rfl
  have hm9858 : R.eq 13 24 = false := R.symmF (hm2_of hnomono 7 3 5 rfl)
  have hm9985 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm10031 : R.eq 23 26 = false := hm2_of hnomono 2 7 5 rfl
  have hm9855 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm10059 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm9954 : R.eq 17 23 = false := hm2_of hnomono 6 2 7 rfl
  have hm9957 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm10045 : R.eq 12 23 = false := hm2_of hnomono 5 2 7 rfl
  have hm9905 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm9926 : R.eq 8 23 = false := hm2_of hnomono 4 2 7 rfl
  have hm9937 : R.eq 8 25 = false := R.symmF (hm2_of hnomono 7 4 2 rfl)
  have hm9978 : R.eq 12 26 = false := R.symmF (hm2_of hnomono 7 5 2 rfl)
  have hm10023 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm9977 : R.eq 4 24 = false := R.symmF (hm2_of hnomono 7 3 1 rfl)
  have hm9981 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm9861 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm9874 : R.eq 11 26 = false := R.symmF (hm2_of hnomono 7 5 1 rfl)
  have hm9895 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm9960 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm9992 : R.eq 23 24 = false := hm2_of hnomono 2 7 3 rfl
  have hm10048 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm9897 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm9921 : R.eq 19 27 = false := R.symmF (hm2_of hnomono 7 6 4 rfl)
  have hm9973 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm9875 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm9962 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm10027 : R.eq 7 25 = false := R.symmF (hm2_of hnomono 7 4 1 rfl)
  have hr9909 : R.eq 23 27 = false → R.eq 23 18 = false → R.eq 23 4 = false → R.eq 27 18 = false → R.eq 27 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 2 7 6 3 1 rfl
  have hr9917 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr9929 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 23 = false → R.eq 9 5 = false → R.eq 9 23 = false → R.eq 5 23 = false → False := hr4_of hnorain 5 4 3 2 7 rfl
  have hr9945 : R.eq 23 27 = false → R.eq 23 20 = false → R.eq 23 14 = false → R.eq 27 20 = false → R.eq 27 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 2 7 6 5 4 rfl
  have hr9971 : R.eq 26 14 = false → R.eq 26 9 = false → R.eq 26 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 7 5 4 3 1 rfl
  have hr9972 : R.eq 23 27 = false → R.eq 23 18 = false → R.eq 23 13 = false → R.eq 27 18 = false → R.eq 27 13 = false → R.eq 18 13 = false → False := hr4_of hnorain 2 7 6 3 5 rfl
  have hr10004 : R.eq 27 20 = false → R.eq 27 14 = false → R.eq 27 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 6 5 4 1 rfl
  have hr10009 : R.eq 27 17 = false → R.eq 27 2 = false → R.eq 27 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 7 6 2 1 0 rfl
  have hr10013 : R.eq 23 25 = false → R.eq 23 9 = false → R.eq 23 13 = false → R.eq 25 9 = false → R.eq 25 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 2 7 4 3 5 rfl
  have hr10016 : R.eq 24 13 = false → R.eq 24 14 = false → R.eq 24 7 = false → R.eq 13 14 = false → R.eq 13 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 7 3 5 4 1 rfl
  have hr10018 : R.eq 23 26 = false → R.eq 23 14 = false → R.eq 23 9 = false → R.eq 26 14 = false → R.eq 26 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 7 5 4 3 rfl
  have hr10021 : R.eq 9 5 = false → R.eq 9 23 = false → R.eq 9 27 = false → R.eq 5 23 = false → R.eq 5 27 = false → R.eq 23 27 = false → False := hr4_of hnorain 4 3 2 7 6 rfl
  have hr10028 : R.eq 9 13 = false → R.eq 9 11 = false → R.eq 9 0 = false → R.eq 13 11 = false → R.eq 13 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 4 3 5 1 0 rfl
  have hr10037 : R.eq 17 23 = false → R.eq 17 26 = false → R.eq 17 14 = false → R.eq 23 26 = false → R.eq 23 14 = false → R.eq 26 14 = false → False := hr4_of hnorain 6 2 7 5 4 rfl
  have hr10038 : R.eq 23 26 = false → R.eq 23 14 = false → R.eq 23 7 = false → R.eq 26 14 = false → R.eq 26 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 2 7 5 4 1 rfl
  have hr10051 : R.eq 18 13 = false → R.eq 18 12 = false → R.eq 18 23 = false → R.eq 13 12 = false → R.eq 13 23 = false → R.eq 12 23 = false → False := hr4_of hnorain 6 3 5 2 7 rfl
  have hr9852 : R.eq 14 8 = false → R.eq 14 23 = false → R.eq 14 27 = false → R.eq 8 23 = false → R.eq 8 27 = false → R.eq 23 27 = false → False := hr4_of hnorain 5 4 2 7 6 rfl
  have hr9896 : R.eq 20 12 = false → R.eq 20 23 = false → R.eq 20 25 = false → R.eq 12 23 = false → R.eq 12 25 = false → R.eq 23 25 = false → False := hr4_of hnorain 6 5 2 7 4 rfl
  have hr9965 : R.eq 13 14 = false → R.eq 13 7 = false → R.eq 13 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 3 5 4 1 0 rfl
  have hr9846 : R.eq 17 23 = false → R.eq 17 26 = false → R.eq 17 11 = false → R.eq 23 26 = false → R.eq 23 11 = false → R.eq 26 11 = false → False := hr4_of hnorain 6 2 7 5 1 rfl
  have hr9894 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 7 6 3 5 4 rfl
  have hr9889 : R.eq 13 12 = false → R.eq 13 23 = false → R.eq 13 27 = false → R.eq 12 23 = false → R.eq 12 27 = false → R.eq 23 27 = false → False := hr4_of hnorain 3 5 2 7 6 rfl
  have hr9961 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 13 14 = false → R.eq 13 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 6 3 5 4 1 rfl
  have hr9872 : R.eq 23 27 = false → R.eq 23 19 = false → R.eq 23 7 = false → R.eq 27 19 = false → R.eq 27 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 2 7 6 4 1 rfl
  have hr9841 : R.eq 27 19 = false → R.eq 27 9 = false → R.eq 27 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 7 6 4 3 5 rfl
  have hr9942 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 13 14 = false → R.eq 13 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 6 3 5 4 2 rfl
  have hr9831 : R.eq 27 20 = false → R.eq 27 11 = false → R.eq 27 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 7 6 5 1 0 rfl
  have hr9873 : R.eq 27 18 = false → R.eq 27 13 = false → R.eq 27 12 = false → R.eq 18 13 = false → R.eq 18 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 7 6 3 5 2 rfl
  have c10079 : R.eq 4 23 = false → R.eq 4 27 = false → R.eq 18 23 = false → False := fun a0 a1 a2 => let u0 := hm9844; let u1 := hm9931; let u2 := hm10047; hr9909 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c10083 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9851; let u2 := hm9920; hr9917 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c10086 : R.eq 5 14 = false → R.eq 9 23 = false → R.eq 14 23 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9880; let u2 := hm10029; hr9929 (R.symmF u0) (R.symmF a0) a2 (R.symmF u1) a1 u2
  have c10096 : R.eq 14 23 = false → R.eq 20 23 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9931; let u1 := hm9952; let u2 := hm10044; hr9945 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c10109 : R.eq 4 14 = false → R.eq 4 26 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9890; let u2 := hm9920; hr9971 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c10110 : R.eq 13 23 = false → R.eq 18 23 = false → R.eq 13 27 = false → False := fun a0 a1 a2 => let u0 := hm9931; let u1 := hm10006; let u2 := hm10047; hr9972 u0 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c10130 : R.eq 7 20 = false → R.eq 7 27 = false → R.eq 14 27 = false → False := fun a0 a1 a2 => let u0 := hm9952; let u1 := hm10044; let u2 := hm10050; hr10004 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c10133 : R.eq 0 17 = false → R.eq 0 27 = false → R.eq 2 27 = false → False := fun a0 a1 a2 => let u0 := hm9876; let u1 := hm9996; let u2 := hm10036; hr10009 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c10137 : R.eq 9 23 = false → R.eq 13 23 = false → R.eq 13 25 = false → False := fun a0 a1 a2 => let u0 := hm10008; let u1 := hm10049; let u2 := hm10052; hr10013 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c10140 : R.eq 7 13 = false → R.eq 7 24 = false → R.eq 14 24 = false → False := fun a0 a1 a2 => let u0 := hm9858; let u1 := hm9985; let u2 := hm10050; hr10016 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u2)
  have c10141 : R.eq 9 23 = false → R.eq 14 23 = false → R.eq 9 26 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm9890; let u2 := hm10031; hr10018 u2 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c10143 : R.eq 5 27 = false → R.eq 9 23 = false → R.eq 9 27 = false → False := fun a0 a1 a2 => let u0 := hm9880; let u1 := hm9931; let u2 := hm10029; hr10021 (R.symmF u0) a1 a2 u2 a0 u1
  have c10148 : R.eq 0 9 = false → R.eq 0 13 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm9855; let u1 := hm10008; let u2 := hm10059; hr10028 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10152 : R.eq 14 17 = false → R.eq 17 26 = false → R.eq 14 23 = false → False := fun a0 a1 a2 => let u0 := hm9890; let u1 := hm9954; let u2 := hm10031; hr10037 u1 a1 (R.symmF a0) u2 (R.symmF a2) (R.symmF u0)
  have c10153 : R.eq 7 23 = false → R.eq 7 26 = false → R.eq 14 23 = false → False := fun a0 a1 a2 => let u0 := hm9890; let u1 := hm10031; let u2 := hm10050; hr10038 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c10159 : R.eq 12 18 = false → R.eq 13 23 = false → R.eq 18 23 = false → False := fun a0 a1 a2 => let u0 := hm9957; let u1 := hm10006; let u2 := hm10045; hr10051 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c10168 : R.eq 25 27 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9890; let u1 := hm9905; let u2 := hm9926; let u3 := hm9931; let u4 := hm9937; let u5 := hm9952; let u6 := hm9978; let u7 := hm10023; let u8 := hm10044; let u9 := hm10045; let u10 := hm10052; let u11 := R.transF1 (R.symm 26 27 a1) u6; let u12 := R.transF1 (R.symm 26 27 a1) u0; let u13 := R.transF1 a0 u5; let u14 := R.transF1 a0 u11; let u15 := R.transF1 (R.symm 25 27 a0) u4; let u16 := r4_1 hr9852 (R.symmF u7) u12 u2 u15 u3; let u17 := R.transF1 (R.symm 14 23 u16) (R.symmF u8); hr9896 (R.symmF u1) u17 u13 u9 u14 u10
  have c10170 : R.eq 7 13 = false → R.eq 0 14 = false → R.eq 7 24 = false → False := fun a0 a1 a2 => let u0 := hm9920; let u1 := hm9977; let u2 := hm9981; let u3 := hm9985; let u4 := hm10008; let u5 := hm10050; let u6 := R.symm 13 0 (r4_2 hr9965 u3 (R.symmF a0) (R.symmF u5) (R.symmF a1) (R.symmF u2)); let u7 := R.transF2 (R.symm 0 13 u6) (R.symmF u4); let u8 := of_f (fun u_h => c10083 u7 a1 u_h); let u9 := of_f (fun u_h => c10140 a0 a2 u_h); R.transC u8 u9 u1
  have c10171 : R.eq 20 23 = true → R.eq 26 27 = true → False := fun a0 a1 => let u0 := hm9861; let u1 := hm9874; let u2 := hm9890; let u3 := hm9895; let u4 := hm9926; let u5 := hm9931; let u6 := hm9954; let u7 := hm9960; let u8 := hm9981; let u9 := hm9985; let u10 := hm9992; let u11 := hm10006; let u12 := hm10008; let u13 := hm10023; let u14 := hm10029; let u15 := hm10031; let u16 := hm10036; let u17 := hm10044; let u18 := hm10047; let u19 := hm10050; let u20 := hm10059; let u21 := R.transF1 (R.symm 26 27 a1) u2; let u22 := R.transF1 (R.symm 20 23 a0) u17; let u23 := R.transF1 (R.symm 20 23 a0) u7; let u24 := R.transF1 a1 u16; let u25 := R.symm 17 11 (r4_2 hr9846 u6 u24 u15 (R.symmF u23) (R.symmF u1)); let u26 := r4_4 hr9852 (R.symmF u13) u22 u21 u4 u5; let u27 := of_f (fun u_h => c10152 u_h u24 u22); let u28 := R.trans 11 17 14 u25 (R.symm 14 17 u27); let u29 := R.transF1 (R.symm 11 14 u28) u20; let u30 := R.transF1 (R.symm 11 17 u25) u20; let u31 := R.transF1 (R.symm 8 27 u26) u3; let u32 := of_f (fun u_h => c10133 u30 u_h u31); let u33 := R.trans 0 27 26 u32 (R.symm 26 27 a1); let u34 := R.transF1 (R.symm 0 26 u33) (R.symmF u8); let u35 := of_f (fun u_h => c10153 u_h u34 u22); let u36 := R.transF2 (R.symm 7 23 u35) u10; let u37 := of_f (fun u_h => c10170 u_h u29 u36); let u38 := R.trans 13 7 23 (R.symm 7 13 u37) u35; let u39 := R.transF2 (R.symm 13 23 u38) u5; let u40 := R.transF1 (R.symm 13 23 u38) u12; let u41 := R.symm 18 14 (r4_4 hr9894 (R.symmF u18) (R.symmF u39) (R.symmF u21) (R.symmF u11) u9); let u42 := of_f (fun u_h => c10086 u_h u40 u22); R.transC u42 u41 u0
  have c10172 : R.eq 26 27 = true → False := fun a0 => let u0 := hm9835; let u1 := hm9890; let u2 := hm9931; let u3 := hm9952; let u4 := hm9957; let u5 := hm9978; let u6 := hm9985; let u7 := hm10044; let u8 := hm10045; let u9 := hm10049; let u10 := hm10052; let u11 := of_t (fun u_h => c10171 u_h a0); let u12 := of_t (fun u_h => c10168 u_h a0); let u13 := R.transF1 (R.symm 26 27 a0) u1; let u14 := R.transF1 (R.symm 26 27 a0) u5; let u15 := of_f (fun u_h => c10096 u_h u11 u13); let u16 := R.transF1 (R.symm 14 23 u15) u0; let u17 := R.transF1 (R.symm 14 23 u15) u6; let u18 := of_f (fun u_h => c10137 u16 u17 u_h); let u19 := r4_2 hr9889 (R.symmF u4) u17 u8 u14 u2; R.transC (R.symm 13 25 u18) u19 u12
  have c10173 : R.eq 14 27 = true → R.eq 0 17 = false → R.eq 0 14 = false → R.eq 9 23 = false → False := fun a0 a1 a2 a3 => let u0 := hm9835; let u1 := hm10029; let u2 := hm10036; let u3 := hm10048; let u4 := R.transF1 (R.symm 14 27 a0) u0; let u5 := R.transF1 (R.symm 14 27 a0) a2; let u6 := of_f (fun u_h => c10133 a1 u5 u_h); let u7 := of_f (fun u_h => c10143 u_h a3 u4); R.transC u6 (R.symm 5 27 u7) u3
  have c10174 : R.eq 14 27 = false → R.eq 7 18 = true → R.eq 18 23 = false → R.eq 14 18 = false → False := fun a0 a1 a2 a3 => let u0 := hm9905; let u1 := hm9931; let u2 := hm9985; let u3 := hm10006; let u4 := hm10044; let u5 := hm10047; let u6 := hm10050; let u7 := R.transF2 (R.symm 7 18 a1) u5; let u8 := of_f (fun u_h => c10130 u_h u7 a0); let u9 := R.symm 27 13 (r4_1 hr9894 (R.symmF u5) (R.symmF a0) (R.symmF u3) (R.symmF a3) u2); let u10 := R.transF2 (R.symm 13 27 u9) (R.symmF u1); let u11 := R.trans 18 7 20 (R.symm 7 18 a1) u8; let u12 := of_f (fun u_h => c10159 u_h u10 a2); R.transC u12 u11 u0
  have c10175 : R.eq 0 14 = false → R.eq 7 13 = false → False := fun a0 a1 => let u0 := hm9835; let u1 := hm9844; let u2 := hm9897; let u3 := hm9920; let u4 := hm9921; let u5 := hm9931; let u6 := hm9954; let u7 := hm9973; let u8 := hm9981; let u9 := hm9985; let u10 := hm9992; let u11 := hm10006; let u12 := hm10008; let u13 := hm10047; let u14 := hm10050; let u15 := R.symm 13 0 (r4_2 hr9965 u9 (R.symmF a1) (R.symmF u14) (R.symmF a0) (R.symmF u8)); let u16 := of_f (fun u_h => c10170 a1 a0 u_h); let u17 := R.transF2 (R.symm 0 13 u15) (R.symmF u12); let u18 := R.transF2 (R.symm 7 24 u16) (R.symmF u10); let u19 := of_f (fun u_h => c10083 u17 a0 u_h); let u20 := R.transF2 u19 u1; let u21 := R.symm 18 7 (r4_2 hr9961 (R.symmF u11) (R.symmF u20) u9 (R.symmF a1) (R.symmF u14)); let u22 := R.transF2 (R.symm 7 18 u21) u13; let u23 := R.transF2 u21 u18; let u24 := R.symm 23 19 (r4_1 hr9872 u5 (R.symmF u18) (R.symmF u4) (R.symmF u22) (R.symmF u2)); let u25 := of_f (fun u_h => c10174 u_h u21 u23 u20); let u26 := R.transF1 (R.symm 14 27 u25) u9; let u27 := R.transF1 (R.symm 14 27 u25) u0; let u28 := of_f (fun u_h => c10110 u_h u23 u26); let u29 := R.symm 19 13 (r4_4 hr9841 (R.symmF u4) (R.symmF u27) (R.symmF u26) (R.symmF u7) u12); let u30 := R.transF1 (R.symm 13 23 u28) u12; let u31 := R.transF1 u24 u6; let u32 := of_f (fun u_h => c10173 u25 u_h a0 u30); let u33 := R.trans 0 13 19 u15 u29; R.transC (R.symm 0 17 u32) u33 u31
  have c10176 : R.eq 14 27 = true → R.eq 13 23 = false → False := fun a0 a1 => let u0 := hm9835; let u1 := hm9875; let u2 := hm9921; let u3 := hm9926; let u4 := hm9973; let u5 := hm9985; let u6 := hm10006; let u7 := hm10008; let u8 := hm10023; let u9 := hm10047; let u10 := R.transF1 (R.symm 14 27 a0) u5; let u11 := R.transF1 (R.symm 14 27 a0) u0; let u12 := of_f (fun u_h => c10110 a1 u_h u10); let u13 := R.symm 19 13 (r4_4 hr9841 (R.symmF u2) (R.symmF u11) (R.symmF u10) (R.symmF u4) u7); let u14 := R.transF2 (R.symm 14 27 a0) (R.symmF u9); let u15 := R.transF1 u12 u3; let u16 := R.transF1 u13 u1; hr9942 (R.symmF u6) (R.symmF u14) (R.symmF u15) u5 (R.symmF u16) (R.symmF u8)
  have c10177 : R.eq 0 14 = true → R.eq 14 17 = false → False := fun a0 a1 => let u0 := hm9835; let u1 := hm9851; let u2 := hm9855; let u3 := hm9874; let u4 := hm9931; let u5 := hm9952; let u6 := hm9957; let u7 := hm9960; let u8 := hm9962; let u9 := hm9985; let u10 := hm10006; let u11 := hm10031; let u12 := hm10036; let u13 := hm10044; let u14 := hm10045; let u15 := hm10047; let u16 := hm10059; let u17 := of_t (fun u_h => c10172 u_h); let u18 := R.transF2 (R.symm 0 14 a0) u13; let u19 := R.transF2 (R.symm 0 14 a0) (R.symmF u9); let u20 := R.transF2 (R.symm 0 14 a0) (R.symmF u0); let u21 := R.transF1 (R.symm 0 14 a0) (R.symmF u1); let u22 := R.transF2 (R.symm 0 14 a0) a1; let u23 := of_f (fun u_h => c10148 u20 u19 u_h); let u24 := R.transF2 (R.symm 9 11 u23) u3; let u25 := of_f (fun u_h => c10109 u21 u_h u24); let u26 := R.transF2 (R.symm 4 26 u25) u17; let u27 := R.transF2 (R.symm 4 26 u25) (R.symmF u11); let u28 := of_f (fun u_h => c10079 u27 u26 u_h); let u29 := R.transF1 (R.symm 18 23 u28) u10; let u30 := R.transF1 u28 u14; let u31 := of_t (fun u_h => c10176 u_h u29); let u32 := R.transF2 (R.symm 0 14 a0) u31; let u33 := R.symm 27 11 (r4_1 hr9831 (R.symmF u5) (R.symmF u32) (R.symmF u7) (R.symmF u18) (R.symmF u16)); let u34 := of_f (fun u_h => c10133 u22 u32 u_h); let u35 := R.transF1 (R.symm 11 27 u33) (R.symmF u2); let u36 := R.transF1 (R.symm 2 27 u34) (R.symmF u8); hr9873 (R.symmF u15) (R.symmF u35) (R.symmF u36) (R.symmF u10) (R.symmF u30) (R.symmF u6)
  have c10178 : R.eq 18 23 = true → R.eq 7 13 = true → R.eq 14 27 = false → False := fun a0 a1 _ => let u0 := hm9835; let u1 := hm9897; let u2 := hm9921; let u3 := hm9931; let u4 := hm9973; let u5 := hm10006; let u6 := hm10008; let u7 := hm10027; let u8 := hm10049; let u9 := hm10050; let u10 := hm10052; let u11 := of_t (fun u_h => c10172 u_h); let u12 := R.transF2 a1 u7; let u13 := R.transF2 a1 u1; let u14 := R.transF1 (R.symm 18 23 a0) u5; let u15 := R.transF2 (R.symm 7 13 a1) u14; let u16 := of_f (fun u_h => c10137 u_h u14 u12); let u17 := R.transF1 (R.symm 9 23 u16) (R.symmF u0); let u18 := of_f (fun u_h => c10153 u15 u_h u17); let u19 := R.trans 13 7 26 (R.symm 7 13 a1) u18; let u20 := R.transF2 (R.symm 13 26 u19) u11; let u21 := R.symm 27 9 (r4_1 hr9841 (R.symmF u2) (R.symmF u20) (R.symmF u4) (R.symmF u13) u6); R.transC (R.symm 9 23 u16) u21 u3
  have c10179 : R.eq 13 23 = false → R.eq 7 13 = true → R.eq 18 23 = false → False := fun a0 a1 a2 => let u0 := hm9835; let u1 := hm10006; let u2 := hm10027; let u3 := hm10047; let u4 := hm10049; let u5 := hm10050; let u6 := hm10052; let u7 := of_t (fun u_h => c10172 u_h); let u8 := R.transF2 (R.symm 7 13 a1) a0; let u9 := of_f (fun u_h => c10110 a0 a2 u_h); let u10 := R.transF2 a1 u2; let u11 := R.transF2 (R.symm 13 27 u9) (R.symmF u7); let u12 := of_f (fun u_h => c10137 u_h a0 u10); let u13 := R.transF2 (R.symm 7 13 a1) u11; let u14 := R.transF1 (R.symm 9 23 u12) (R.symmF u0); c10153 u8 u13 u14
  have c10180 : R.eq 14 27 = false → R.eq 7 13 = true → False := fun a0 a1 => let u0 := hm9897; let u1 := hm9921; let u2 := hm9931; let u3 := hm9973; let u4 := hm9985; let u5 := hm10008; let u6 := hm10031; let u7 := of_t (fun u_h => c10172 u_h); let u8 := R.transF2 a1 u0; let u9 := of_t (fun u_h => c10178 u_h a1 a0); let u10 := of_f (fun u_h => c10179 u_h a1 u9); let u11 := R.transF2 (R.symm 13 23 u10) u2; let u12 := R.symm 27 9 (r4_1 hr9841 (R.symmF u1) (R.symmF u11) (R.symmF u3) (R.symmF u8) u5); let u13 := R.transF1 (R.symm 13 23 u10) (R.symmF u4); let u14 := R.transF1 (R.symm 13 23 u10) u5; let u15 := R.transF2 (R.symm 9 27 u12) (R.symmF u7); c10141 u14 u13 u15
  have c10181 : R.eq 7 13 = true → False := fun a0 => let u0 := hm9835; let u1 := hm9897; let u2 := hm9921; let u3 := hm9973; let u4 := hm9985; let u5 := hm10008; let u6 := of_f (fun u_h => c10180 u_h a0); let u7 := R.transF2 a0 u1; let u8 := R.transF1 (R.symm 14 27 u6) u4; let u9 := R.transF1 (R.symm 14 27 u6) u0; hr9841 (R.symmF u2) (R.symmF u9) (R.symmF u8) (R.symmF u3) (R.symmF u7) u5
  exact let u0 := hm9874; let u1 := hm9890; let u2 := hm9931; let u3 := hm9952; let u4 := hm9954; let u5 := hm9960; let u6 := hm10031; let u7 := hm10036; let u8 := hm10044; let u9 := hm10059; let u10 := of_t (fun u_h => c10181 u_h); let u11 := of_f (fun u_h => c10175 u_h u10); let u12 := of_f (fun u_h => c10177 u11 u_h); let u13 := R.transF2 (R.symm 0 14 u11) u8; let u14 := R.transF1 (R.symm 0 14 u11) (R.symmF u9); let u15 := R.trans 0 14 17 u11 u12; let u16 := R.transF2 u12 u1; let u17 := R.transF1 (R.symm 14 17 u12) u14; let u18 := R.transF2 (R.symm 0 17 u15) u7; let u19 := R.symm 23 11 (r4_4 hr9846 u4 u16 (R.symmF u17) u6 (R.symmF u0)); let u20 := R.symm 27 11 (r4_1 hr9831 (R.symmF u3) (R.symmF u18) (R.symmF u5) (R.symmF u13) (R.symmF u9)); R.transC (R.symm 11 23 u19) u20 u2

end TournamentEdgeColor.MaxLean
