/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import TournamentEdgeColor.MaxLeanCore

@[expose] public section
namespace TournamentEdgeColor.MaxLean

theorem bad24_0 : ¬ PathGood 2 4 (codeToTourney 5 332) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 5 332 c
  have hm364 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm380 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm383 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm370 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm378 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm381 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm372 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm387 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm391 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm371 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm375 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm377 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm366 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm382 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm394 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm367 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm388 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm389 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm384 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm363 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hr365 : R.eq 0 6 = false → R.eq 0 9 = false → R.eq 0 5 = false → R.eq 6 9 = false → R.eq 6 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 1 0 4 3 2 rfl
  have hr373 : R.eq 5 1 = false → R.eq 5 6 = false → R.eq 5 7 = false → R.eq 1 6 = false → R.eq 1 7 = false → R.eq 6 7 = false → False := hr4_of hnorain 3 2 0 4 1 rfl
  have hr374 : R.eq 0 3 = false → R.eq 0 5 = false → R.eq 0 8 = false → R.eq 3 5 = false → R.eq 3 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 1 0 3 2 4 rfl
  have hr376 : R.eq 8 9 = false → R.eq 8 4 = false → R.eq 8 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 4 3 1 0 rfl
  have hr379 : R.eq 7 2 = false → R.eq 7 1 = false → R.eq 7 3 = false → R.eq 2 1 = false → R.eq 2 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 4 1 2 0 3 rfl
  have hr386 : R.eq 3 4 = false → R.eq 3 2 = false → R.eq 3 8 = false → R.eq 4 2 = false → R.eq 4 8 = false → R.eq 2 8 = false → False := hr4_of hnorain 0 3 1 2 4 rfl
  have hr393 : R.eq 7 0 = false → R.eq 7 3 = false → R.eq 7 5 = false → R.eq 0 3 = false → R.eq 0 5 = false → R.eq 3 5 = false → False := hr4_of hnorain 4 1 0 3 2 rfl
  have hr395 : R.eq 8 7 = false → R.eq 8 0 = false → R.eq 8 3 = false → R.eq 7 0 = false → R.eq 7 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 2 4 1 0 3 rfl
  have c396 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 5 6 = false → False := fun a0 a1 a2 => let u0 := hm364; let u1 := hm380; let u2 := hm383; hr365 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c397 : R.eq 1 7 = false → R.eq 5 6 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm370; let u1 := hm378; let u2 := hm381; hr373 (R.symmF u2) a1 a2 u0 a0 u1
  have c398 : R.eq 0 5 = false → R.eq 0 8 = false → R.eq 3 8 = false → False := fun a0 a1 a2 => let u0 := hm372; let u1 := hm387; let u2 := hm391; hr374 u0 a0 a1 u2 a2 u1
  have c399 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm371; let u1 := hm375; let u2 := hm377; hr376 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c400 : R.eq 1 7 = false → R.eq 2 3 = false → R.eq 3 7 = false → False := fun a0 a1 a2 => let u0 := hm366; let u1 := hm382; let u2 := hm394; hr379 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c402 : R.eq 2 3 = false → R.eq 3 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm367; let u1 := hm388; let u2 := hm389; hr386 u0 (R.symmF a0) a1 (R.symmF u2) a2 u1
  have c405 : R.eq 0 5 = false → R.eq 3 7 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm372; let u1 := hm384; let u2 := hm391; hr393 (R.symmF u1) (R.symmF a1) (R.symmF a2) u0 a0 u2
  have c406 : R.eq 0 8 = false → R.eq 3 7 = false → R.eq 3 8 = false → False := fun a0 a1 a2 => let u0 := hm363; let u1 := hm372; let u2 := hm384; hr395 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c407 : R.eq 4 8 = true → R.eq 5 7 = false → False := fun a0 a1 => let u0 := hm367; let u1 := hm371; let u2 := hm378; let u3 := hm381; let u4 := hm383; let u5 := hm387; let u6 := hm391; let u7 := hm394; let u8 := R.transF1 (R.symm 4 8 a0) u1; let u9 := R.transF1 (R.symm 4 8 a0) u0; let u10 := of_f (fun u_h => c398 u_h u8 u9); let u11 := of_f (fun u_h => c406 u8 u_h u9); let u12 := R.transF2 u10 u4; let u13 := R.transF1 (R.symm 3 7 u11) u7; c397 u13 u12 a1
  have c409 : R.eq 0 5 = false → R.eq 5 7 = false → False := fun a0 a1 => let u0 := hm363; let u1 := hm366; let u2 := hm388; let u3 := hm389; let u4 := of_t (fun u_h => c407 u_h a1); let u5 := of_f (fun u_h => c405 a0 u_h a1); let u6 := R.transF1 u5 u1; let u7 := R.transF2 (R.symm 3 7 u5) u0; c402 u6 u7 u4
  have c410 : R.eq 5 7 = false → False := fun a0 => let u0 := hm364; let u1 := hm377; let u2 := hm387; let u3 := of_t (fun u_h => c407 u_h a0); let u4 := of_f (fun u_h => c409 u_h a0); let u5 := R.transF2 (R.symm 0 5 u4) u0; let u6 := R.transF2 (R.symm 0 5 u4) u2; c399 u6 u5 u3
  exact let u0 := hm375; let u1 := hm378; let u2 := hm380; let u3 := hm381; let u4 := hm382; let u5 := hm383; let u6 := hm384; let u7 := hm387; let u8 := hm388; let u9 := hm391; let u10 := hm394; let u11 := of_f (fun u_h => c410 u_h); let u12 := R.transF1 u11 u6; let u13 := R.transF1 (R.symm 5 7 u11) u3; let u14 := R.transF1 (R.symm 5 7 u11) u9; let u15 := R.transF2 (R.symm 5 7 u11) (R.symmF u1); let u16 := of_f (fun u_h => c396 u12 u_h u15); let u17 := of_f (fun u_h => c400 u13 u_h u14); let u18 := R.transF2 (R.symm 0 9 u16) (R.symmF u0); let u19 := R.transF2 u17 u8; c398 u12 u18 u19

theorem bad24_1 : ¬ PathGood 2 4 (codeToTourney 6 3328) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 6 3328 c
  have hm1387 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm1406 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm1439 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm1418 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm1459 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm1443 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm1451 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm1386 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm1390 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm1395 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm1417 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm1455 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm1383 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm1444 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm1449 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm1375 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm1402 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm1419 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm1377 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm1411 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm1380 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm1426 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm1434 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm1454 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm1457 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm1430 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm1442 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm1448 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm1423 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm1445 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hr1393 : R.eq 5 8 = false → R.eq 5 6 = false → R.eq 5 10 = false → R.eq 8 6 = false → R.eq 8 10 = false → R.eq 6 10 = false → False := hr4_of hnorain 3 2 4 0 5 rfl
  have hr1404 : R.eq 6 10 = false → R.eq 6 13 = false → R.eq 6 4 = false → R.eq 10 13 = false → R.eq 10 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 0 5 3 1 rfl
  have hr1410 : R.eq 5 8 = false → R.eq 5 7 = false → R.eq 5 11 = false → R.eq 8 7 = false → R.eq 8 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 3 2 4 1 5 rfl
  have hr1416 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have hr1420 : R.eq 0 10 = false → R.eq 0 14 = false → R.eq 0 9 = false → R.eq 10 14 = false → R.eq 10 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 1 0 5 4 3 rfl
  have hr1431 : R.eq 4 11 = false → R.eq 4 12 = false → R.eq 4 1 = false → R.eq 11 12 = false → R.eq 11 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 3 1 5 2 0 rfl
  have hr1437 : R.eq 2 11 = false → R.eq 2 14 = false → R.eq 2 6 = false → R.eq 11 14 = false → R.eq 11 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 2 1 5 4 0 rfl
  have hr1440 : R.eq 1 10 = false → R.eq 1 13 = false → R.eq 1 4 = false → R.eq 10 13 = false → R.eq 10 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 2 0 5 3 1 rfl
  have hr1447 : R.eq 4 11 = false → R.eq 4 14 = false → R.eq 4 6 = false → R.eq 11 14 = false → R.eq 11 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 1 5 4 0 rfl
  have hr1458 : R.eq 4 0 = false → R.eq 4 10 = false → R.eq 4 14 = false → R.eq 0 10 = false → R.eq 0 14 = false → R.eq 10 14 = false → False := hr4_of hnorain 3 1 0 5 4 rfl
  have hr1367 : R.eq 10 14 = false → R.eq 10 9 = false → R.eq 10 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 0 5 4 3 1 rfl
  have hr1381 : R.eq 4 11 = false → R.eq 4 12 = false → R.eq 4 8 = false → R.eq 11 12 = false → R.eq 11 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 3 1 5 2 4 rfl
  have hr1366 : R.eq 8 7 = false → R.eq 8 11 = false → R.eq 8 13 = false → R.eq 7 11 = false → R.eq 7 13 = false → R.eq 11 13 = false → False := hr4_of hnorain 2 4 1 5 3 rfl
  have hr1369 : R.eq 5 8 = false → R.eq 5 7 = false → R.eq 5 0 = false → R.eq 8 7 = false → R.eq 8 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 3 2 4 1 0 rfl
  have hr1371 : R.eq 11 14 = false → R.eq 11 9 = false → R.eq 11 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 1 5 4 3 2 rfl
  have c1468 : R.eq 5 6 = false → R.eq 5 10 = false → R.eq 8 10 = false → False := fun a0 a1 a2 => let u0 := hm1387; let u1 := hm1406; let u2 := hm1439; hr1393 u1 a0 a1 (R.symmF u2) a2 u0
  have c1473 : R.eq 4 6 = false → R.eq 6 13 = false → R.eq 4 10 = false → False := fun a0 a1 a2 => let u0 := hm1387; let u1 := hm1418; let u2 := hm1459; hr1404 u0 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u2)
  have c1477 : R.eq 5 7 = false → R.eq 5 11 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm1406; let u1 := hm1443; let u2 := hm1451; hr1410 u0 a0 a1 (R.symmF u1) a2 u2
  have c1480 : R.eq 1 9 = false → R.eq 1 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm1386; let u1 := hm1390; let u2 := hm1395; hr1416 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c1481 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm1386; let u1 := hm1417; let u2 := hm1455; hr1420 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c1486 : R.eq 1 4 = false → R.eq 1 11 = false → R.eq 4 12 = false → False := fun a0 a1 a2 => let u0 := hm1383; let u1 := hm1444; let u2 := hm1449; hr1431 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c1491 : R.eq 2 6 = false → R.eq 6 11 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm1375; let u1 := hm1402; let u2 := hm1419; hr1437 u1 a2 a0 u0 (R.symmF a1) (R.symmF u2)
  have c1493 : R.eq 1 4 = false → R.eq 1 13 = false → R.eq 4 10 = false → False := fun a0 a1 a2 => let u0 := hm1377; let u1 := hm1418; let u2 := hm1459; hr1440 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c1496 : R.eq 4 6 = false → R.eq 6 11 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm1375; let u1 := hm1419; let u2 := hm1444; hr1447 u2 a2 a0 u0 (R.symmF a1) (R.symmF u1)
  have c1501 : R.eq 0 14 = false → R.eq 4 10 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm1411; let u1 := hm1417; let u2 := hm1455; hr1458 (R.symmF u0) a1 a2 u1 a0 u2
  have c1508 : R.eq 9 10 = true → R.eq 13 14 = true → False := fun a0 a1 => let u0 := hm1380; let u1 := hm1395; let u2 := hm1406; let u3 := hm1418; let u4 := hm1426; let u5 := hm1434; let u6 := hm1439; let u7 := hm1444; let u8 := hm1454; let u9 := hm1457; let u10 := hm1459; let u11 := R.transF1 (R.symm 9 10 a0) u4; let u12 := R.transF1 (R.symm 9 10 a0) u1; let u13 := R.transF1 (R.symm 9 10 a0) u0; let u14 := R.transF1 (R.symm 13 14 a1) u10; let u15 := of_f (fun u_h => c1468 u_h u12 u13); let u16 := R.transF2 u15 u9; let u17 := of_f (fun u_h => c1473 u_h u16 u11); let u18 := of_f (fun u_h => c1501 u_h u11 u14); let u19 := R.transF1 (R.symm 5 6 u15) u5; let u20 := R.transF2 u17 u7; let u21 := R.transF1 (R.symm 0 14 u18) (R.symmF u8); c1491 u19 u20 u21
  have c1509 : R.eq 13 14 = true → False := fun a0 => let u0 := hm1377; let u1 := hm1386; let u2 := hm1387; let u3 := hm1390; let u4 := hm1426; let u5 := hm1430; let u6 := hm1439; let u7 := hm1442; let u8 := hm1443; let u9 := hm1444; let u10 := hm1448; let u11 := hm1449; let u12 := hm1451; let u13 := hm1455; let u14 := hm1457; let u15 := hm1459; let u16 := of_t (fun u_h => c1508 u_h a0); let u17 := R.transF1 (R.symm 13 14 a0) u15; let u18 := R.symm 10 4 (r4_2 hr1367 u13 (R.symmF u16) (R.symmF u1) (R.symmF u17) (R.symmF u4)); let u19 := R.transF1 u18 u0; let u20 := R.transF2 (R.symm 4 10 u18) (R.symmF u2); let u21 := R.transF2 (R.symm 4 10 u18) u5; let u22 := of_f (fun u_h => c1486 u19 u_h u21); let u23 := of_f (fun u_h => c1496 u20 u_h u17); let u24 := R.transF1 (R.symm 1 11 u22) (R.symmF u3); let u25 := R.transF1 (R.symm 6 11 u23) (R.symmF u6); let u26 := of_f (fun u_h => c1477 u_h u24 u25); let u27 := r4_2 hr1381 u9 u21 u11 (R.symmF u25) (R.symmF u10); let u28 := R.transF2 u26 u14; let u29 := R.transF2 u27 u15; hr1366 (R.symmF u8) u25 u29 u12 u28 u7
  have c1510 : R.eq 4 14 = false → R.eq 9 10 = false → False := fun a0 a1 => let u0 := hm1377; let u1 := hm1386; let u2 := hm1387; let u3 := hm1390; let u4 := hm1426; let u5 := hm1430; let u6 := hm1439; let u7 := hm1442; let u8 := hm1443; let u9 := hm1444; let u10 := hm1448; let u11 := hm1449; let u12 := hm1451; let u13 := hm1455; let u14 := hm1457; let u15 := hm1459; let u16 := R.symm 10 4 (r4_2 hr1367 u13 (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u4)); let u17 := R.transF1 u16 u0; let u18 := R.transF2 (R.symm 4 10 u16) (R.symmF u2); let u19 := R.transF2 (R.symm 4 10 u16) u5; let u20 := of_f (fun u_h => c1486 u17 u_h u19); let u21 := of_f (fun u_h => c1496 u18 u_h a0); let u22 := R.transF1 (R.symm 1 11 u20) (R.symmF u3); let u23 := R.transF1 (R.symm 6 11 u21) (R.symmF u6); let u24 := of_f (fun u_h => c1477 u_h u22 u23); let u25 := R.transF2 u24 u14; let u26 := r4_2 hr1366 (R.symmF u8) u23 u12 u25 u7; let u27 := r4_2 hr1381 u9 u19 u11 (R.symmF u23) (R.symmF u10); R.transC u27 u26 u15
  have c1511 : R.eq 9 10 = false → False := fun a0 => let u0 := hm1375; let u1 := hm1380; let u2 := hm1386; let u3 := hm1395; let u4 := hm1406; let u5 := hm1411; let u6 := hm1418; let u7 := hm1419; let u8 := hm1423; let u9 := hm1439; let u10 := hm1442; let u11 := hm1443; let u12 := hm1445; let u13 := hm1451; let u14 := hm1455; let u15 := hm1457; let u16 := hm1459; let u17 := of_f (fun u_h => c1510 u_h a0); let u18 := R.transF1 (R.symm 4 14 u17) u5; let u19 := R.transF2 (R.symm 4 14 u17) (R.symmF u7); let u20 := R.transF2 (R.symm 4 14 u17) (R.symmF u14); let u21 := of_f (fun u_h => c1473 u19 u_h u20); let u22 := of_f (fun u_h => c1481 u_h u18 a0); let u23 := R.transF1 (R.symm 6 13 u21) (R.symmF u9); let u24 := R.transF2 (R.symm 0 9 u22) (R.symmF u1); let u25 := R.transF2 (R.symm 0 9 u22) (R.symmF u3); let u26 := r4_1 hr1369 u4 (R.symmF u25) (R.symmF u11) (R.symmF u24) (R.symmF u12); let u27 := R.transF2 (R.symm 5 7 u26) u8; let u28 := R.transF2 u26 u15; let u29 := R.transF2 (R.symm 5 7 u26) u13; let u30 := r4_1 hr1366 (R.symmF u11) u23 u13 u28 u10; let u31 := R.symm 11 9 (r4_1 hr1371 u0 (R.symmF u29) (R.symmF u2) (R.symmF u27) (R.symmF u3)); R.transC u30 (R.symm 9 11 u31) u1
  exact let u0 := hm1377; let u1 := hm1380; let u2 := hm1390; let u3 := hm1395; let u4 := hm1406; let u5 := hm1418; let u6 := hm1419; let u7 := hm1426; let u8 := hm1439; let u9 := hm1457; let u10 := hm1459; let u11 := of_t (fun u_h => c1509 u_h); let u12 := of_f (fun u_h => c1511 u_h); let u13 := R.transF1 u12 u0; let u14 := R.transF1 (R.symm 9 10 u12) u7; let u15 := R.transF1 (R.symm 9 10 u12) u3; let u16 := R.transF1 (R.symm 9 10 u12) u1; let u17 := of_f (fun u_h => c1468 u_h u15 u16); let u18 := R.transF2 (R.symm 5 6 u17) u6; let u19 := R.transF1 (R.symm 5 6 u17) u2; let u20 := R.transF2 u17 u9; let u21 := of_f (fun u_h => c1480 u13 u_h u18); let u22 := of_f (fun u_h => c1473 u_h u20 u14); let u23 := R.transF2 (R.symm 1 14 u21) (R.symmF u11); let u24 := R.transF1 u22 u19; c1493 u24 u23 u14

theorem bad24_2 : ¬ PathGood 2 4 (codeToTourney 6 4358) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 6 4358 c
  have hm1378 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm1441 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm1444 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm1387 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm1408 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm1430 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm1372 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm1433 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm1447 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm1370 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm1376 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm1389 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm1396 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm1398 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm1399 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm1410 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm1412 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm1413 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm1414 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm1427 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm1434 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm1449 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm1383 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm1423 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm1428 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm1431 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm1392 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm1401 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm1440 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hr1385 : R.eq 1 12 = false → R.eq 1 13 = false → R.eq 1 4 = false → R.eq 12 13 = false → R.eq 12 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 0 2 5 3 1 rfl
  have hr1394 : R.eq 12 14 = false → R.eq 12 7 = false → R.eq 12 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 2 5 4 1 0 rfl
  have hr1395 : R.eq 5 12 = false → R.eq 5 11 = false → R.eq 5 0 = false → R.eq 12 11 = false → R.eq 12 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 3 2 5 1 0 rfl
  have hr1404 : R.eq 1 12 = false → R.eq 1 14 = false → R.eq 1 7 = false → R.eq 12 14 = false → R.eq 12 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 0 2 5 4 1 rfl
  have hr1435 : R.eq 10 1 = false → R.eq 10 8 = false → R.eq 10 7 = false → R.eq 1 8 = false → R.eq 1 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 5 0 2 4 1 rfl
  have hr1386 : R.eq 9 5 = false → R.eq 9 12 = false → R.eq 9 10 = false → R.eq 5 12 = false → R.eq 5 10 = false → R.eq 12 10 = false → False := hr4_of hnorain 4 3 2 5 0 rfl
  have hr1371 : R.eq 4 2 = false → R.eq 4 12 = false → R.eq 4 10 = false → R.eq 2 12 = false → R.eq 2 10 = false → R.eq 12 10 = false → False := hr4_of hnorain 3 1 2 5 0 rfl
  have hr1422 : R.eq 9 4 = false → R.eq 9 0 = false → R.eq 9 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 4 3 1 0 2 rfl
  have hr1438 : R.eq 1 8 = false → R.eq 1 9 = false → R.eq 1 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 0 2 4 3 1 rfl
  have hr1367 : R.eq 5 8 = false → R.eq 5 7 = false → R.eq 5 0 = false → R.eq 8 7 = false → R.eq 8 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 3 2 4 1 0 rfl
  have hr1415 : R.eq 12 14 = false → R.eq 12 9 = false → R.eq 12 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 2 5 4 3 1 rfl
  have hr1436 : R.eq 4 2 = false → R.eq 4 8 = false → R.eq 4 6 = false → R.eq 2 8 = false → R.eq 2 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 3 1 2 4 0 rfl
  have hr1445 : R.eq 6 1 = false → R.eq 6 12 = false → R.eq 6 13 = false → R.eq 1 12 = false → R.eq 1 13 = false → R.eq 12 13 = false → False := hr4_of hnorain 4 0 2 5 3 rfl
  have hr1366 : R.eq 10 1 = false → R.eq 10 8 = false → R.eq 10 9 = false → R.eq 1 8 = false → R.eq 1 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 5 0 2 4 3 rfl
  have hr1390 : R.eq 7 2 = false → R.eq 7 12 = false → R.eq 7 10 = false → R.eq 2 12 = false → R.eq 2 10 = false → R.eq 12 10 = false → False := hr4_of hnorain 4 1 2 5 0 rfl
  have hr1373 : R.eq 13 4 = false → R.eq 13 0 = false → R.eq 13 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 3 1 0 2 rfl
  have hr1368 : R.eq 11 2 = false → R.eq 11 8 = false → R.eq 11 6 = false → R.eq 2 8 = false → R.eq 2 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 5 1 2 4 0 rfl
  have hr1377 : R.eq 4 2 = false → R.eq 4 12 = false → R.eq 4 14 = false → R.eq 2 12 = false → R.eq 2 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 3 1 2 5 4 rfl
  have hr1369 : R.eq 13 5 = false → R.eq 13 8 = false → R.eq 13 6 = false → R.eq 5 8 = false → R.eq 5 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 5 3 2 4 0 rfl
  have hr1380 : R.eq 5 12 = false → R.eq 5 14 = false → R.eq 5 7 = false → R.eq 12 14 = false → R.eq 12 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 2 5 4 1 rfl
  have c1451 : R.eq 1 4 = false → R.eq 1 13 = false → R.eq 4 12 = false → False := fun a0 a1 a2 => let u0 := hm1378; let u1 := hm1441; let u2 := hm1444; hr1385 u0 a1 a0 u2 (R.symmF a2) (R.symmF u1)
  have c1454 : R.eq 0 12 = false → R.eq 0 14 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm1387; let u1 := hm1408; let u2 := hm1430; hr1394 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c1455 : R.eq 0 5 = false → R.eq 0 12 = false → R.eq 5 11 = false → False := fun a0 a1 a2 => let u0 := hm1372; let u1 := hm1433; let u2 := hm1447; hr1395 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c1460 : R.eq 1 7 = false → R.eq 1 14 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm1378; let u1 := hm1387; let u2 := hm1408; hr1404 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c1462 : R.eq 0 12 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 _ => let u0 := hm1370; let u1 := hm1376; let u2 := hm1378; let u3 := hm1389; let u4 := hm1396; let u5 := hm1398; let u6 := hm1399; let u7 := hm1408; let u8 := hm1410; let u9 := hm1412; let u10 := hm1413; let u11 := hm1414; let u12 := hm1427; let u13 := hm1430; let u14 := hm1434; let u15 := hm1447; let u16 := hm1449; let u17 := of_f (fun u_h => c1454 a0 a1 u_h); let u18 := R.transF1 u17 u2; let u19 := R.transF2 (R.symm 7 12 u17) (R.symmF u11); let u20 := R.transF1 u17 u15; let u21 := R.symm 10 8 (r4_1 hr1435 (R.symmF u0) (R.symmF u19) u14 u18 (R.symmF u12)); let u22 := R.transF1 (R.symm 8 10 u21) (R.symmF u1); let u23 := R.transF1 (R.symm 8 10 u21) u16; let u24 := R.transF1 (R.symm 8 10 u21) u4; let u25 := r4_1 hr1386 (R.symmF u3) u22 u15 u24 (R.symmF u11); let u26 := R.transF1 u25 u2; let u27 := R.transF1 (R.symm 9 12 u25) u8; let u28 := r4_2 hr1371 (R.symmF u6) u27 u9 u23 (R.symmF u11); let u29 := R.transF1 u28 u0; let u30 := R.symm 9 0 (r4_1 hr1422 (R.symmF u8) (R.symmF u26) (R.symmF u5) (R.symmF u29) u10); let u31 := R.symm 8 4 (r4_4 hr1438 u14 u26 u29 u1 (R.symmF u8)); let u32 := R.transF2 (R.symm 0 9 u30) (R.symmF u3); let u33 := R.transF1 (R.symm 4 8 u31) u5; hr1367 u4 u20 (R.symmF u32) (R.symmF u12) (R.symmF u33) (R.symmF u13)
  have c1466 : R.eq 4 12 = false → R.eq 4 14 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm1383; let u1 := hm1387; let u2 := hm1410; hr1415 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c1473 : R.eq 0 9 = false → R.eq 1 4 = false → R.eq 1 9 = false → False := fun a0 a1 a2 => let u0 := hm1398; let u1 := hm1410; let u2 := hm1413; hr1422 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c1479 : R.eq 1 7 = false → R.eq 7 10 = false → R.eq 8 10 = false → False := fun a0 a1 a2 => let u0 := hm1370; let u1 := hm1427; let u2 := hm1434; hr1435 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u1)
  have c1480 : R.eq 2 6 = false → R.eq 4 6 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm1399; let u1 := hm1423; let u2 := hm1449; hr1436 (R.symmF u0) a2 a1 u2 a0 (R.symmF u1)
  have c1482 : R.eq 1 4 = false → R.eq 1 9 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm1376; let u1 := hm1410; let u2 := hm1434; hr1438 u2 a1 a0 u0 (R.symmF a2) (R.symmF u1)
  have c1486 : R.eq 1 13 = false → R.eq 6 12 = false → R.eq 6 13 = false → False := fun a0 a1 a2 => let u0 := hm1378; let u1 := hm1428; let u2 := hm1444; hr1445 (R.symmF u1) a1 a2 u0 a0 u2
  have c1488 : R.eq 9 12 = true → R.eq 13 14 = true → False := fun a0 _ => let u0 := hm1370; let u1 := hm1376; let u2 := hm1378; let u3 := hm1389; let u4 := hm1396; let u5 := hm1398; let u6 := hm1399; let u7 := hm1410; let u8 := hm1412; let u9 := hm1414; let u10 := hm1427; let u11 := hm1430; let u12 := hm1431; let u13 := hm1434; let u14 := hm1447; let u15 := hm1449; let u16 := R.transF1 a0 u2; let u17 := R.transF2 (R.symm 9 12 a0) (R.symmF u9); let u18 := R.transF1 (R.symm 9 12 a0) u7; let u19 := R.symm 10 8 (r4_1 hr1366 (R.symmF u0) (R.symmF u17) u13 u16 u1); let u20 := R.transF1 (R.symm 8 10 u19) u15; let u21 := r4_2 hr1371 (R.symmF u6) u18 u8 u20 (R.symmF u9); let u22 := R.transF1 u21 u0; let u23 := of_f (fun u_h => c1473 u_h u22 u16); let u24 := of_f (fun u_h => c1482 u22 u16 u_h); let u25 := R.transF2 (R.symm 0 9 u23) (R.symmF u3); let u26 := R.transF1 (R.symm 4 8 u24) u5; let u27 := r4_1 hr1367 u4 (R.symmF u25) (R.symmF u10) (R.symmF u26) (R.symmF u11); let u28 := R.transF2 u27 u14; let u29 := R.transF1 (R.symm 8 10 u19) u10; hr1390 (R.symmF u12) u28 u29 u8 u20 (R.symmF u9)
  have c1489 : R.eq 8 10 = true → R.eq 9 12 = false → False := fun a0 a1 => let u0 := hm1376; let u1 := hm1389; let u2 := hm1396; let u3 := hm1414; let u4 := hm1447; let u5 := R.transF1 (R.symm 8 10 a0) (R.symmF u0); let u6 := R.transF1 (R.symm 8 10 a0) u2; hr1386 (R.symmF u1) a1 u5 u4 u6 (R.symmF u3)
  have c1490 : R.eq 1 13 = false → R.eq 13 14 = true → False := fun a0 a1 => let u0 := hm1378; let u1 := hm1392; let u2 := hm1396; let u3 := hm1398; let u4 := hm1401; let u5 := hm1412; let u6 := hm1413; let u7 := hm1423; let u8 := hm1433; let u9 := hm1440; let u10 := hm1441; let u11 := hm1447; let u12 := hm1449; let u13 := of_t (fun u_h => c1488 u_h a1); let u14 := R.transF1 (R.symm 13 14 a1) u10; let u15 := of_f (fun u_h => c1466 u_h u14 u13); let u16 := R.transF1 (R.symm 4 12 u15) u3; let u17 := R.transF1 u15 u0; let u18 := R.symm 13 0 (r4_1 hr1373 (R.symmF u10) (R.symmF a0) (R.symmF u3) (R.symmF u17) u6); let u19 := R.transF1 a1 u4; let u20 := R.transF2 (R.symm 0 13 u18) (R.symmF u9); let u21 := of_f (fun u_h => c1486 a0 u_h u19); let u22 := of_f (fun u_h => c1455 u20 u16 u_h); let u23 := R.transF1 u21 u5; let u24 := R.transF2 (R.symm 6 12 u21) (R.symmF u8); let u25 := R.transF1 (R.symm 5 11 u22) (R.symmF u2); hr1368 (R.symmF u1) (R.symmF u25) (R.symmF u24) u12 u23 (R.symmF u7)
  have c1491 : R.eq 13 14 = true → False := fun a0 => let u0 := hm1383; let u1 := hm1398; let u2 := hm1408; let u3 := hm1414; let u4 := hm1430; let u5 := hm1441; let u6 := of_f (fun u_h => c1490 u_h a0); let u7 := of_t (fun u_h => c1488 u_h a0); let u8 := of_t (fun u_h => c1489 u_h u7); let u9 := R.transF1 (R.symm 13 14 a0) u5; let u10 := R.transF1 a0 u2; let u11 := R.transF2 (R.symm 1 13 u6) (R.symmF u10); let u12 := of_f (fun u_h => c1479 u11 u_h u8); let u13 := R.transF2 (R.symm 7 10 u12) u3; let u14 := of_f (fun u_h => c1460 u11 u_h u13); let u15 := R.transF2 (R.symm 1 14 u14) (R.symmF u0); let u16 := R.transF2 (R.symm 1 13 u6) (R.symmF u5); let u17 := of_f (fun u_h => c1473 u_h u16 u15); let u18 := R.transF2 (R.symm 0 9 u17) u0; let u19 := of_f (fun u_h => c1454 u_h u18 u13); let u20 := R.transF1 (R.symm 0 12 u19) (R.symmF u1); c1466 u20 u9 u7
  have c1492 : R.eq 1 4 = false → R.eq 1 9 = false → False := fun a0 a1 => let u0 := hm1383; let u1 := hm1389; let u2 := hm1396; let u3 := hm1398; let u4 := hm1408; let u5 := hm1427; let u6 := hm1430; let u7 := hm1440; let u8 := hm1441; let u9 := hm1444; let u10 := hm1447; let u11 := of_t (fun u_h => c1491 u_h); let u12 := of_f (fun u_h => c1482 a0 a1 u_h); let u13 := of_f (fun u_h => c1473 u_h a0 a1); let u14 := R.transF1 (R.symm 4 8 u12) u3; let u15 := R.transF2 (R.symm 0 9 u13) u0; let u16 := R.transF2 (R.symm 0 9 u13) (R.symmF u1); let u17 := r4_1 hr1367 u2 (R.symmF u16) (R.symmF u5) (R.symmF u14) (R.symmF u6); let u18 := R.transF2 u17 u7; let u19 := R.transF2 u17 u10; let u20 := of_f (fun u_h => c1454 u_h u15 u19); let u21 := R.transF1 (R.symm 0 12 u20) (R.symmF u3); let u22 := of_f (fun u_h => c1451 a0 u_h u21); let u23 := R.transF2 (R.symm 1 13 u22) u11; let u24 := of_f (fun u_h => c1460 u_h u23 u19); R.transC (R.symm 1 7 u24) u22 u18
  have c1493 : R.eq 1 4 = true → False := fun a0 => let u0 := hm1370; let u1 := hm1378; let u2 := hm1387; let u3 := hm1399; let u4 := hm1401; let u5 := hm1408; let u6 := hm1412; let u7 := hm1414; let u8 := hm1428; let u9 := hm1431; let u10 := hm1434; let u11 := hm1449; let u12 := R.transF2 a0 u8; let u13 := R.transF2 a0 u0; let u14 := R.transF2 a0 u1; let u15 := R.transF2 a0 u10; let u16 := of_f (fun u_h => c1480 u_h u12 u15); let u17 := r4_4 hr1371 (R.symmF u3) u14 u13 u6 (R.symmF u7); let u18 := R.transF2 (R.symm 2 6 u16) u4; let u19 := R.transF1 (R.symm 2 10 u17) (R.symmF u9); let u20 := R.transF1 (R.symm 2 10 u17) (R.symmF u11); let u21 := of_f (fun u_h => c1479 u_h u19 u20); let u22 := r4_2 hr1377 (R.symmF u3) u14 u6 u18 u2; let u23 := R.transF2 (R.symm 1 7 u21) u5; R.transC a0 u22 u23
  have c1504 : R.eq 1 13 = false → False := fun a0 => let u0 := hm1383; let u1 := hm1398; let u2 := hm1413; let u3 := hm1441; let u4 := hm1444; let u5 := of_t (fun u_h => c1491 u_h); let u6 := of_t (fun u_h => c1493 u_h); let u7 := of_f (fun u_h => c1492 u6 u_h); let u8 := R.transF2 (R.symm 1 9 u7) u0; let u9 := of_f (fun u_h => c1451 u6 a0 u_h); let u10 := R.symm 13 0 (r4_1 hr1373 (R.symmF u3) (R.symmF a0) (R.symmF u1) (R.symmF u6) u2); let u11 := R.transF1 (R.symm 4 12 u9) u1; let u12 := R.transF2 (R.symm 0 13 u10) u5; c1462 u11 u12 u8
  have c1514 : R.eq 1 7 = true → False := fun a0 => let u0 := hm1378; let u1 := hm1387; let u2 := hm1389; let u3 := hm1396; let u4 := hm1401; let u5 := hm1408; let u6 := hm1423; let u7 := hm1428; let u8 := hm1434; let u9 := hm1440; let u10 := hm1447; let u11 := of_t (fun u_h => c1493 u_h); let u12 := of_f (fun u_h => c1492 u11 u_h); let u13 := R.transF2 (R.symm 1 9 u12) (R.symmF u2); let u14 := of_f (fun u_h => c1504 u_h); let u15 := R.transF1 (R.symm 1 13 u14) (R.symmF u7); let u16 := R.transF1 (R.symm 1 13 u14) (R.symmF u8); let u17 := r4_4 hr1369 (R.symmF u9) (R.symmF u16) (R.symmF u15) u3 (R.symmF u6); let u18 := R.transF2 (R.symm 5 6 u17) u4; let u19 := R.transF1 (R.symm 1 7 a0) (R.symmF u13); let u20 := R.transF2 a0 u0; hr1380 u10 u18 u19 u1 (R.symmF u20) (R.symmF u5)
  exact let u0 := hm1378; let u1 := hm1383; let u2 := hm1408; let u3 := hm1414; let u4 := of_t (fun u_h => c1493 u_h); let u5 := of_f (fun u_h => c1492 u4 u_h); let u6 := R.transF2 (R.symm 1 9 u5) u1; let u7 := R.transF2 u5 u0; let u8 := of_t (fun u_h => c1489 u_h u7); let u9 := of_t (fun u_h => c1514 u_h); let u10 := of_f (fun u_h => c1460 u9 u6 u_h); let u11 := of_f (fun u_h => c1479 u9 u_h u8); R.transC (R.symm 7 10 u11) u10 u3

theorem bad24_3 : ¬ PathGood 2 4 (codeToTourney 6 8762) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 6 8762 c
  have hm1377 : R.eq 8 9 = false := R.symmF (hm2_of hnomono 3 4 2 rfl)
  have hm1421 : R.eq 4 9 = false := hm2_of hnomono 1 3 4 rfl
  have hm1439 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm1385 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm1423 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm1450 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm1392 : R.eq 3 13 = false := hm2_of hnomono 0 3 5 rfl
  have hm1412 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm1424 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm1411 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm1429 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm1437 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm1395 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm1459 : R.eq 3 9 = false := hm2_of hnomono 0 3 4 rfl
  have hm1406 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm1452 : R.eq 4 13 = false := hm2_of hnomono 1 3 5 rfl
  have hm1465 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm1368 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm1425 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm1393 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm1420 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm1428 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm1441 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm1446 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm1405 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm1371 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm1372 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm1410 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm1432 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hr1394 : R.eq 11 4 = false → R.eq 11 9 = false → R.eq 11 8 = false → R.eq 4 9 = false → R.eq 4 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 5 1 3 4 2 rfl
  have hr1402 : R.eq 0 1 = false → R.eq 0 5 = false → R.eq 0 13 = false → R.eq 1 5 = false → R.eq 1 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 1 0 2 3 5 rfl
  have hr1407 : R.eq 0 3 = false → R.eq 0 13 = false → R.eq 0 14 = false → R.eq 3 13 = false → R.eq 3 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 1 0 3 5 4 rfl
  have hr1413 : R.eq 14 6 = false → R.eq 14 1 = false → R.eq 14 2 = false → R.eq 6 1 = false → R.eq 6 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 5 4 0 2 1 rfl
  have hr1414 : R.eq 10 3 = false → R.eq 10 9 = false → R.eq 10 8 = false → R.eq 3 9 = false → R.eq 3 8 = false → R.eq 9 8 = false → False := hr4_of hnorain 5 0 3 4 2 rfl
  have hr1448 : R.eq 8 2 = false → R.eq 8 4 = false → R.eq 8 13 = false → R.eq 2 4 = false → R.eq 2 13 = false → R.eq 4 13 = false → False := hr4_of hnorain 4 2 1 3 5 rfl
  have hr1390 : R.eq 2 4 = false → R.eq 2 13 = false → R.eq 2 14 = false → R.eq 4 13 = false → R.eq 4 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 2 1 3 5 4 rfl
  have hr1463 : R.eq 4 9 = false → R.eq 4 6 = false → R.eq 4 1 = false → R.eq 9 6 = false → R.eq 9 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 1 3 4 0 2 rfl
  have hr1404 : R.eq 2 0 = false → R.eq 2 3 = false → R.eq 2 9 = false → R.eq 0 3 = false → R.eq 0 9 = false → R.eq 3 9 = false → False := hr4_of hnorain 2 1 0 3 4 rfl
  have hr1383 : R.eq 9 7 = false → R.eq 9 0 = false → R.eq 9 1 = false → R.eq 7 0 = false → R.eq 7 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 3 4 1 0 2 rfl
  have hr1418 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 1 = false → R.eq 7 0 = false → R.eq 7 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 4 1 0 2 rfl
  have hr1391 : R.eq 1 2 = false → R.eq 1 4 = false → R.eq 1 13 = false → R.eq 2 4 = false → R.eq 2 13 = false → R.eq 4 13 = false → False := hr4_of hnorain 0 2 1 3 5 rfl
  have hr1403 : R.eq 9 6 = false → R.eq 9 1 = false → R.eq 9 2 = false → R.eq 6 1 = false → R.eq 6 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 3 4 0 2 1 rfl
  have c1469 : R.eq 4 8 = false → R.eq 8 11 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm1377; let u1 := hm1421; let u2 := hm1439; hr1394 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c1474 : R.eq 0 5 = false → R.eq 0 13 = false → R.eq 1 13 = false → False := fun a0 a1 a2 => let u0 := hm1385; let u1 := hm1423; let u2 := hm1450; hr1402 u1 a0 a1 u0 a2 u2
  have c1475 : R.eq 0 13 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm1392; let u1 := hm1412; let u2 := hm1424; hr1407 u2 a0 a1 u0 a2 u1
  have c1478 : R.eq 1 14 = false → R.eq 2 6 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm1411; let u1 := hm1429; let u2 := hm1437; hr1413 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c1479 : R.eq 3 8 = false → R.eq 8 10 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm1377; let u1 := hm1395; let u2 := hm1459; hr1414 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u0)
  have c1498 : R.eq 2 13 = false → R.eq 4 8 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm1406; let u1 := hm1452; let u2 := hm1465; hr1448 (R.symmF u2) (R.symmF a1) a2 u0 a0 u1
  have c1503 : R.eq 2 13 = false → R.eq 2 14 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm1368; let u1 := hm1406; let u2 := hm1412; let u3 := hm1452; let u4 := hm1465; let u5 := r4_4 hr1390 u1 a0 a1 u3 u2; let u6 := R.transF2 (R.symm 4 14 u5) (R.symmF u0); c1498 a0 u6 a2
  have c1507 : R.eq 1 4 = false → R.eq 1 9 = false → R.eq 4 6 = false → False := fun a0 a1 a2 => let u0 := hm1421; let u1 := hm1425; let u2 := hm1437; hr1463 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c1510 : R.eq 2 13 = true → R.eq 9 14 = true → False := fun a0 a1 => let u0 := hm1392; let u1 := hm1393; let u2 := hm1412; let u3 := hm1420; let u4 := hm1423; let u5 := hm1424; let u6 := hm1425; let u7 := hm1428; let u8 := hm1429; let u9 := hm1437; let u10 := hm1441; let u11 := hm1446; let u12 := hm1450; let u13 := hm1459; let u14 := R.transF1 (R.symm 2 13 a0) u11; let u15 := R.transF1 (R.symm 2 13 a0) u8; let u16 := R.transF2 (R.symm 2 13 a0) (R.symmF u0); let u17 := R.transF1 (R.symm 9 14 a1) u13; let u18 := of_f (fun u_h => c1474 u_h u14 u15); let u19 := of_f (fun u_h => c1475 u14 u_h u17); let u20 := R.transF2 (R.symm 0 5 u18) u1; let u21 := R.transF1 (R.symm 0 14 u19) (R.symmF u11); let u22 := r4_2 hr1404 (R.symmF u11) u16 u5 u20 u13; let u23 := R.transF1 (R.symm 2 9 u22) u8; let u24 := R.transF2 (R.symm 2 9 u22) (R.symmF u6); let u25 := R.symm 7 1 (r4_4 hr1383 (R.symmF u7) (R.symmF u20) (R.symmF u23) (R.symmF u10) u4); let u26 := of_f (fun u_h => c1478 u_h u24 u21); R.transC (R.symm 1 7 u25) u26 u3
  have c1511 : R.eq 9 14 = true → False := fun a0 => let u0 := hm1405; let u1 := hm1406; let u2 := hm1412; let u3 := hm1420; let u4 := hm1421; let u5 := hm1423; let u6 := hm1424; let u7 := hm1429; let u8 := hm1441; let u9 := hm1446; let u10 := hm1452; let u11 := hm1459; let u12 := of_t (fun u_h => c1510 u_h a0); let u13 := R.transF1 (R.symm 9 14 a0) u11; let u14 := R.transF1 (R.symm 9 14 a0) u4; let u15 := r4_2 hr1390 u1 u12 u10 u14 u2; let u16 := R.transF1 (R.symm 2 14 u15) u9; let u17 := R.transF1 (R.symm 2 14 u15) u7; let u18 := R.symm 7 1 (r4_4 hr1418 (R.symmF u3) (R.symmF u16) (R.symmF u17) (R.symmF u8) u5); let u19 := R.transF2 (R.symm 1 7 u18) (R.symmF u0); let u20 := of_f (fun u_h => c1475 u_h u16 u13); let u21 := r4_2 hr1391 u7 u19 u1 u12 u10; R.transC u20 (R.symm 1 13 u21) u5
  have c1512 : R.eq 2 14 = true → False := fun a0 => let u0 := hm1411; let u1 := hm1420; let u2 := hm1423; let u3 := hm1425; let u4 := hm1428; let u5 := hm1429; let u6 := hm1437; let u7 := hm1441; let u8 := hm1446; let u9 := of_t (fun u_h => c1511 u_h); let u10 := R.transF1 (R.symm 2 14 a0) u8; let u11 := R.transF1 (R.symm 2 14 a0) u5; let u12 := R.transF2 (R.symm 2 14 a0) (R.symmF u0); let u13 := R.transF2 (R.symm 2 14 a0) (R.symmF u9); let u14 := R.symm 7 1 (r4_4 hr1418 (R.symmF u1) (R.symmF u10) (R.symmF u11) (R.symmF u7) u2); let u15 := R.symm 9 1 (r4_1 hr1403 (R.symmF u3) (R.symmF u13) (R.symmF u6) (R.symmF u12) u5); R.transC (R.symm 1 7 u14) u15 u4
  have c1513 : R.eq 4 14 = false → False := fun a0 => let u0 := hm1392; let u1 := hm1393; let u2 := hm1406; let u3 := hm1412; let u4 := hm1420; let u5 := hm1423; let u6 := hm1424; let u7 := hm1425; let u8 := hm1428; let u9 := hm1429; let u10 := hm1437; let u11 := hm1441; let u12 := hm1446; let u13 := hm1450; let u14 := hm1452; let u15 := hm1459; let u16 := of_t (fun u_h => c1512 u_h); let u17 := r4_1 hr1390 u2 u16 u14 a0 u3; let u18 := R.transF1 (R.symm 2 13 u17) u12; let u19 := R.transF1 (R.symm 2 13 u17) u9; let u20 := R.transF2 (R.symm 2 13 u17) (R.symmF u0); let u21 := of_f (fun u_h => c1474 u_h u18 u19); let u22 := R.transF2 (R.symm 0 5 u21) u1; let u23 := r4_2 hr1404 (R.symmF u12) u20 u6 u22 u15; let u24 := R.transF1 (R.symm 2 9 u23) u9; let u25 := R.transF2 (R.symm 2 9 u23) (R.symmF u7); let u26 := R.symm 7 1 (r4_4 hr1383 (R.symmF u8) (R.symmF u22) (R.symmF u24) (R.symmF u11) u5); let u27 := of_f (fun u_h => c1478 u_h u25 u16); R.transC (R.symm 1 7 u26) u27 u4
  have c1517 : R.eq 2 13 = true → R.eq 5 14 = false → False := fun a0 _ => let u0 := hm1392; let u1 := hm1393; let u2 := hm1405; let u3 := hm1411; let u4 := hm1423; let u5 := hm1424; let u6 := hm1428; let u7 := hm1429; let u8 := hm1441; let u9 := hm1446; let u10 := hm1450; let u11 := hm1459; let u12 := of_f (fun u_h => c1513 u_h); let u13 := R.transF2 (R.symm 4 14 u12) (R.symmF u3); let u14 := R.transF1 (R.symm 2 13 a0) u9; let u15 := R.transF1 (R.symm 2 13 a0) u7; let u16 := R.transF2 (R.symm 2 13 a0) (R.symmF u0); let u17 := of_f (fun u_h => c1474 u_h u14 u15); let u18 := R.transF2 (R.symm 0 5 u17) u1; let u19 := r4_2 hr1404 (R.symmF u9) u16 u5 u18 u11; let u20 := R.transF1 (R.symm 2 9 u19) u7; let u21 := R.symm 7 1 (r4_4 hr1383 (R.symmF u6) (R.symmF u18) (R.symmF u20) (R.symmF u8) u4); let u22 := of_f (fun u_h => c1507 u_h u20 u13); R.transC (R.symm 1 4 u22) u21 u2
  have c1518 : R.eq 8 13 = true → False := fun a0 => let u0 := hm1368; let u1 := hm1371; let u2 := hm1372; let u3 := hm1392; let u4 := hm1405; let u5 := hm1410; let u6 := hm1411; let u7 := hm1421; let u8 := hm1423; let u9 := hm1428; let u10 := hm1432; let u11 := hm1439; let u12 := hm1441; let u13 := hm1459; let u14 := of_f (fun u_h => c1513 u_h); let u15 := R.transF2 (R.symm 4 14 u14) (R.symmF u0); let u16 := R.transF2 (R.symm 4 14 u14) (R.symmF u6); let u17 := R.transF1 a0 u3; let u18 := R.transF2 (R.symm 8 13 a0) (R.symmF u5); let u19 := R.transF2 (R.symm 8 13 a0) (R.symmF u10); let u20 := of_f (fun u_h => c1479 u17 u18 u_h); let u21 := of_f (fun u_h => c1469 u15 u19 u_h); let u22 := R.transF1 u20 u1; let u23 := R.transF1 u21 u2; let u24 := R.symm 7 1 (r4_4 hr1383 (R.symmF u9) (R.symmF u23) (R.symmF u22) (R.symmF u12) u8); let u25 := of_f (fun u_h => c1507 u_h u22 u16); R.transC (R.symm 1 4 u25) u24 u4
  exact let u0 := hm1385; let u1 := hm1392; let u2 := hm1393; let u3 := hm1423; let u4 := hm1424; let u5 := hm1425; let u6 := hm1429; let u7 := hm1437; let u8 := hm1446; let u9 := hm1450; let u10 := hm1459; let u11 := hm1465; let u12 := of_t (fun u_h => c1512 u_h); let u13 := of_t (fun u_h => c1518 u_h); let u14 := of_f (fun u_h => c1503 u_h u12 u13); let u15 := R.transF1 (R.symm 2 13 u14) u8; let u16 := R.transF1 (R.symm 2 13 u14) u6; let u17 := R.transF2 (R.symm 2 13 u14) (R.symmF u1); let u18 := of_f (fun u_h => c1517 u14 u_h); let u19 := of_f (fun u_h => c1474 u_h u15 u16); let u20 := R.transF1 (R.symm 5 14 u18) u0; let u21 := R.transF2 (R.symm 0 5 u19) u2; let u22 := of_f (fun u_h => c1478 u20 u_h u12); let u23 := r4_2 hr1404 (R.symmF u8) u17 u4 u21 u10; R.transC (R.symm 2 6 u22) u23 u5

theorem bad24_4 : ¬ PathGood 2 4 (codeToTourney 6 16708) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 6 16708 c
  have hm1368 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm1388 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm1405 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm1400 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm1449 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm1376 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm1417 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm1428 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm1404 : R.eq 6 14 = false := hm2_of hnomono 0 4 5 rfl
  have hm1421 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm1396 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm1436 : R.eq 10 14 = false := R.symmF (hm2_of hnomono 4 5 0 rfl)
  have hm1373 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm1435 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm1446 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm1380 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm1401 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm1430 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm1412 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm1447 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm1441 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm1386 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm1399 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm1426 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm1429 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm1442 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm1381 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm1389 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hr1379 : R.eq 8 14 = false → R.eq 8 13 = false → R.eq 8 3 = false → R.eq 14 13 = false → R.eq 14 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 2 4 5 3 0 rfl
  have hr1394 : R.eq 4 2 = false → R.eq 4 8 = false → R.eq 4 14 = false → R.eq 2 8 = false → R.eq 2 14 = false → R.eq 8 14 = false → False := hr4_of hnorain 3 1 2 4 5 rfl
  have hr1403 : R.eq 12 1 = false → R.eq 12 6 = false → R.eq 12 9 = false → R.eq 1 6 = false → R.eq 1 9 = false → R.eq 6 9 = false → False := hr4_of hnorain 5 2 0 4 3 rfl
  have hr1407 : R.eq 2 1 = false → R.eq 2 6 = false → R.eq 2 14 = false → R.eq 1 6 = false → R.eq 1 14 = false → R.eq 6 14 = false → False := hr4_of hnorain 1 2 0 4 5 rfl
  have hr1409 : R.eq 5 8 = false → R.eq 5 14 = false → R.eq 5 10 = false → R.eq 8 14 = false → R.eq 8 10 = false → R.eq 14 10 = false → False := hr4_of hnorain 3 2 4 5 0 rfl
  have hr1411 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 3 = false → R.eq 8 9 = false → R.eq 8 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 5 2 4 3 0 rfl
  have hr1414 : R.eq 10 6 = false → R.eq 10 7 = false → R.eq 10 2 = false → R.eq 6 7 = false → R.eq 6 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 5 0 4 1 2 rfl
  have hr1418 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 5 2 4 3 1 rfl
  have hr1420 : R.eq 3 6 = false → R.eq 3 7 = false → R.eq 3 2 = false → R.eq 6 7 = false → R.eq 6 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 3 0 4 1 2 rfl
  have hr1427 : R.eq 8 14 = false → R.eq 8 13 = false → R.eq 8 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 2 4 5 3 1 rfl
  have hr1434 : R.eq 3 6 = false → R.eq 3 14 = false → R.eq 3 12 = false → R.eq 6 14 = false → R.eq 6 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 3 0 4 5 2 rfl
  have hr1437 : R.eq 2 8 = false → R.eq 2 9 = false → R.eq 2 3 = false → R.eq 8 9 = false → R.eq 8 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 1 2 4 3 0 rfl
  have hr1406 : R.eq 12 8 = false → R.eq 12 7 = false → R.eq 12 0 = false → R.eq 8 7 = false → R.eq 8 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 2 4 1 0 rfl
  have hr1398 : R.eq 2 1 = false → R.eq 2 6 = false → R.eq 2 9 = false → R.eq 1 6 = false → R.eq 1 9 = false → R.eq 6 9 = false → False := hr4_of hnorain 1 2 0 4 3 rfl
  have c1451 : R.eq 3 8 = false → R.eq 3 14 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm1368; let u1 := hm1388; let u2 := hm1405; hr1379 u0 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c1458 : R.eq 2 14 = false → R.eq 4 8 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm1368; let u1 := hm1400; let u2 := hm1449; hr1394 (R.symmF u1) a1 a2 u2 a0 u0
  have c1462 : R.eq 1 9 = false → R.eq 6 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm1376; let u1 := hm1417; let u2 := hm1428; hr1403 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c1463 : R.eq 1 14 = false → R.eq 2 6 = false → R.eq 2 14 = false → False := fun a0 a1 a2 => let u0 := hm1404; let u1 := hm1421; let u2 := hm1428; hr1407 (R.symmF u1) a1 a2 u2 a0 u0
  have c1465 : R.eq 5 10 = false → R.eq 8 10 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm1368; let u1 := hm1396; let u2 := hm1436; hr1409 u1 a2 a0 u0 a1 (R.symmF u2)
  have c1467 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm1373; let u1 := hm1435; let u2 := hm1446; hr1411 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c1469 : R.eq 2 6 = false → R.eq 2 10 = false → R.eq 7 10 = false → False := fun a0 a1 a2 => let u0 := hm1380; let u1 := hm1401; let u2 := hm1430; hr1414 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u2)
  have c1472 : R.eq 4 8 = false → R.eq 4 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm1373; let u1 := hm1412; let u2 := hm1435; hr1418 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c1474 : R.eq 2 3 = false → R.eq 3 7 = false → R.eq 2 6 = false → False := fun a0 a1 a2 => let u0 := hm1401; let u1 := hm1430; let u2 := hm1447; hr1420 u2 a1 (R.symmF a0) u0 (R.symmF a2) (R.symmF u1)
  have c1479 : R.eq 4 8 = false → R.eq 4 14 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm1368; let u1 := hm1405; let u2 := hm1441; hr1427 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c1483 : R.eq 3 12 = false → R.eq 3 14 = false → R.eq 6 12 = false → False := fun a0 a1 a2 => let u0 := hm1386; let u1 := hm1404; let u2 := hm1447; hr1434 u2 a1 a0 u1 a2 (R.symmF u0)
  have c1484 : R.eq 2 3 = false → R.eq 3 8 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm1373; let u1 := hm1446; let u2 := hm1449; hr1437 u2 a2 a0 u0 (R.symmF a1) (R.symmF u1)
  have c1492 : R.eq 4 8 = true → R.eq 3 14 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm1388; let u1 := hm1399; let u2 := hm1405; let u3 := hm1426; let u4 := hm1429; let u5 := hm1435; let u6 := hm1441; let u7 := hm1442; let u8 := hm1447; let u9 := R.transF1 (R.symm 4 8 a0) u1; let u10 := R.transF2 a0 u6; let u11 := R.symm 12 0 (r4_2 hr1406 (R.symmF u5) (R.symmF a2) (R.symmF u3) (R.symmF u9) (R.symmF u4)); let u12 := of_f (fun u_h => c1451 u_h a1 u10); let u13 := R.transF2 (R.symm 3 8 u12) u5; let u14 := of_f (fun u_h => c1483 u13 a1 u_h); R.transC u11 (R.symm 6 12 u14) u7
  have c1493 : R.eq 7 12 = false → R.eq 9 14 = true → False := fun a0 a1 => let u0 := hm1386; let u1 := hm1388; let u2 := hm1400; let u3 := hm1417; let u4 := hm1421; let u5 := hm1428; let u6 := hm1435; let u7 := hm1441; let u8 := hm1446; let u9 := hm1447; let u10 := hm1449; let u11 := R.transF1 (R.symm 9 14 a1) u8; let u12 := of_t (fun u_h => c1492 u_h u11 a0); let u13 := R.transF2 (R.symm 9 14 a1) (R.symmF u0); let u14 := of_f (fun u_h => c1472 u12 u_h u13); let u15 := R.transF2 (R.symm 4 12 u14) u0; let u16 := of_f (fun u_h => c1479 u12 u15 u_h); let u17 := of_f (fun u_h => c1458 u_h u12 u15); let u18 := R.transF1 u16 u1; let u19 := R.transF2 (R.symm 2 14 u17) (R.symmF u11); let u20 := of_f (fun u_h => c1467 u18 u_h u13); let u21 := of_f (fun u_h => c1484 u19 u18 u_h); let u22 := R.transF1 (R.symm 2 9 u21) u4; let u23 := of_f (fun u_h => c1462 u22 u_h u13); R.transC u20 (R.symm 6 12 u23) u9
  have c1494 : R.eq 9 14 = true → False := fun a0 => let u0 := hm1401; let u1 := hm1417; let u2 := hm1421; let u3 := hm1428; let u4 := hm1430; let u5 := hm1435; let u6 := hm1446; let u7 := hm1447; let u8 := hm1449; let u9 := of_f (fun u_h => c1493 u_h a0); let u10 := R.transF1 (R.symm 7 12 u9) u0; let u11 := R.transF1 (R.symm 7 12 u9) u4; let u12 := R.transF1 (R.symm 9 14 a0) u6; let u13 := of_f (fun u_h => c1483 u_h u12 u10); let u14 := R.transF1 u13 u11; let u15 := R.transF1 (R.symm 3 12 u13) (R.symmF u6); let u16 := R.transF2 (R.symm 3 12 u13) (R.symmF u5); let u17 := of_f (fun u_h => c1462 u_h u10 u15); let u18 := of_f (fun u_h => c1484 u14 u16 u_h); R.transC u17 (R.symm 2 9 u18) u2
  have c1495 : R.eq 3 14 = false → R.eq 7 12 = true → False := fun a0 a1 => let u0 := hm1401; let u1 := hm1417; let u2 := hm1421; let u3 := hm1428; let u4 := hm1430; let u5 := hm1435; let u6 := hm1446; let u7 := hm1447; let u8 := hm1449; let u9 := of_t (fun u_h => c1494 u_h); let u10 := R.transF1 (R.symm 7 12 a1) u0; let u11 := of_f (fun u_h => c1483 u_h a0 u10); let u12 := R.transF1 (R.symm 3 12 u11) (R.symmF u6); let u13 := R.transF1 (R.symm 7 12 a1) u4; let u14 := of_f (fun u_h => c1462 u_h u10 u12); let u15 := R.transF1 u11 u13; let u16 := R.transF2 (R.symm 3 12 u11) (R.symmF u5); let u17 := of_f (fun u_h => c1484 u15 u16 u_h); let u18 := R.transF2 (R.symm 2 9 u17) u9; let u19 := R.transF2 (R.symm 2 9 u17) (R.symmF u1); let u20 := of_f (fun u_h => c1463 u_h u19 u18); R.transC (R.symm 1 9 u14) u20 u9
  have c1496 : R.eq 3 14 = true → R.eq 9 12 = false → False := fun a0 a1 => let u0 := hm1368; let u1 := hm1386; let u2 := hm1435; let u3 := hm1446; let u4 := R.transF2 (R.symm 3 14 a0) (R.symmF u0); let u5 := R.transF2 (R.symm 3 14 a0) (R.symmF u1); c1467 u4 u5 a1
  have c1497 : R.eq 9 12 = false → False := fun a0 => let u0 := hm1386; let u1 := hm1388; let u2 := hm1400; let u3 := hm1435; let u4 := hm1441; let u5 := hm1446; let u6 := hm1449; let u7 := of_t (fun u_h => c1494 u_h); let u8 := of_t (fun u_h => c1496 u_h a0); let u9 := of_t (fun u_h => c1495 u8 u_h); let u10 := of_t (fun u_h => c1492 u_h u8 u9); let u11 := of_f (fun u_h => c1472 u10 u_h a0); let u12 := R.transF2 (R.symm 4 12 u11) u0; let u13 := of_f (fun u_h => c1479 u10 u12 u_h); let u14 := of_f (fun u_h => c1458 u_h u10 u12); let u15 := R.transF2 (R.symm 2 14 u14) (R.symmF u7); let u16 := R.transF1 u13 u1; let u17 := of_f (fun u_h => c1484 u_h u16 u15); R.transC (R.symm 2 3 u17) u14 u8
  have c1507 : R.eq 2 14 = true → False := fun a0 => let u0 := hm1376; let u1 := hm1404; let u2 := hm1417; let u3 := hm1421; let u4 := hm1428; let u5 := of_t (fun u_h => c1494 u_h); let u6 := of_f (fun u_h => c1497 u_h); let u7 := R.transF1 u6 u0; let u8 := R.transF2 (R.symm 2 14 a0) (R.symmF u1); let u9 := R.transF2 (R.symm 2 14 a0) (R.symmF u5); hr1398 (R.symmF u3) u8 u9 u4 u7 u2
  exact let u0 := hm1368; let u1 := hm1381; let u2 := hm1389; let u3 := hm1417; let u4 := hm1421; let u5 := hm1428; let u6 := hm1430; let u7 := hm1436; let u8 := hm1446; let u9 := hm1447; let u10 := hm1449; let u11 := of_f (fun u_h => c1497 u_h); let u12 := R.transF1 (R.symm 9 12 u11) u8; let u13 := R.transF1 (R.symm 9 12 u11) u3; let u14 := of_f (fun u_h => c1483 u12 u_h u13); let u15 := R.transF2 (R.symm 3 14 u14) (R.symmF u7); let u16 := R.transF2 (R.symm 3 14 u14) (R.symmF u0); let u17 := of_t (fun u_h => c1507 u_h); let u18 := R.transF1 u14 u17; let u19 := of_f (fun u_h => c1484 u18 u16 u_h); let u20 := R.transF2 (R.symm 2 9 u19) (R.symmF u3); let u21 := R.transF2 (R.symm 2 9 u19) (R.symmF u2); let u22 := of_f (fun u_h => c1474 u18 u_h u20); let u23 := of_f (fun u_h => c1463 u_h u20 u17); let u24 := R.transF2 u22 u15; let u25 := R.transF1 (R.symm 1 14 u23) (R.symmF u1); let u26 := of_f (fun u_h => c1469 u20 u_h u24); let u27 := R.transF1 (R.symm 2 10 u26) (R.symmF u21); let u28 := R.transF1 (R.symm 2 10 u26) (R.symmF u10); c1465 u27 u28 u25

theorem bad24_5 : ¬ PathGood 2 4 (codeToTourney 6 16770) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 6 16770 c
  have hm1383 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm1390 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm1421 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm1371 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm1376 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm1416 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm1381 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm1412 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm1439 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm1370 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm1441 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm1398 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm1405 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm1448 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm1397 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm1399 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm1434 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm1389 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm1391 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm1410 : R.eq 7 14 = false := hm2_of hnomono 1 4 5 rfl
  have hm1415 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm1423 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm1428 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm1442 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm1443 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm1447 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm1449 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm1420 : R.eq 7 9 = false := hm2_of hnomono 1 4 3 rfl
  have hm1435 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm1394 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hr1388 : R.eq 13 3 = false → R.eq 13 1 = false → R.eq 13 2 = false → R.eq 3 1 = false → R.eq 3 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 5 3 0 2 1 rfl
  have hr1400 : R.eq 14 11 = false → R.eq 14 0 = false → R.eq 14 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 4 5 1 0 2 rfl
  have hr1419 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 5 2 4 3 1 rfl
  have hr1426 : R.eq 0 1 = false → R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 8 = false → R.eq 1 14 = false → R.eq 8 14 = false → False := hr4_of hnorain 1 0 2 4 5 rfl
  have hr1427 : R.eq 9 4 = false → R.eq 9 0 = false → R.eq 9 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 4 3 1 0 2 rfl
  have hr1433 : R.eq 8 14 = false → R.eq 8 13 = false → R.eq 8 4 = false → R.eq 14 13 = false → R.eq 14 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 2 4 5 3 1 rfl
  have hr1451 : R.eq 4 7 = false → R.eq 4 6 = false → R.eq 4 1 = false → R.eq 7 6 = false → R.eq 7 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 3 1 4 0 2 rfl
  have hr1392 : R.eq 14 13 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 4 5 3 2 1 rfl
  have hr1367 : R.eq 4 7 = false → R.eq 4 14 = false → R.eq 4 12 = false → R.eq 7 14 = false → R.eq 7 12 = false → R.eq 14 12 = false → False := hr4_of hnorain 3 1 4 5 2 rfl
  have hr1382 : R.eq 7 14 = false → R.eq 7 13 = false → R.eq 7 3 = false → R.eq 14 13 = false → R.eq 14 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 1 4 5 3 0 rfl
  have hr1385 : R.eq 12 2 = false → R.eq 12 7 = false → R.eq 12 9 = false → R.eq 2 7 = false → R.eq 2 9 = false → R.eq 7 9 = false → False := hr4_of hnorain 5 2 1 4 3 rfl
  have hr1379 : R.eq 1 2 = false → R.eq 1 7 = false → R.eq 1 9 = false → R.eq 2 7 = false → R.eq 2 9 = false → R.eq 7 9 = false → False := hr4_of hnorain 0 2 1 4 3 rfl
  have hr1369 : R.eq 9 5 = false → R.eq 9 2 = false → R.eq 9 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 3 2 1 0 rfl
  have c1454 : R.eq 1 13 = false → R.eq 2 3 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm1383; let u1 := hm1390; let u2 := hm1421; hr1388 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c1457 : R.eq 0 14 = false → R.eq 1 11 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm1371; let u1 := hm1376; let u2 := hm1416; hr1400 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c1470 : R.eq 4 8 = false → R.eq 4 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm1381; let u1 := hm1412; let u2 := hm1439; hr1419 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u1)
  have c1474 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm1370; let u1 := hm1416; let u2 := hm1441; hr1426 u1 a0 a1 u2 a2 u0
  have c1475 : R.eq 0 9 = false → R.eq 1 4 = false → R.eq 1 9 = false → False := fun a0 a1 a2 => let u0 := hm1398; let u1 := hm1412; let u2 := hm1416; hr1427 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c1480 : R.eq 4 8 = false → R.eq 4 14 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm1370; let u1 := hm1405; let u2 := hm1448; hr1433 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c1488 : R.eq 1 4 = false → R.eq 1 7 = false → R.eq 4 6 = false → False := fun a0 a1 a2 => let u0 := hm1397; let u1 := hm1399; let u2 := hm1434; hr1451 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c1489 : R.eq 12 13 = true → R.eq 9 14 = true → False := fun a0 a1 => let u0 := hm1389; let u1 := hm1391; let u2 := hm1405; let u3 := hm1410; let u4 := hm1415; let u5 := hm1416; let u6 := hm1423; let u7 := hm1428; let u8 := hm1439; let u9 := hm1441; let u10 := hm1442; let u11 := hm1443; let u12 := hm1447; let u13 := hm1448; let u14 := R.transF2 (R.symm 9 14 a1) (R.symmF u0); let u15 := R.transF1 (R.symm 12 13 a0) u4; let u16 := R.transF1 a0 u13; let u17 := of_f (fun u_h => c1470 u_h u16 u14); let u18 := R.transF1 u17 u9; let u19 := R.transF2 (R.symm 4 8 u17) (R.symmF u7); let u20 := of_f (fun u_h => c1488 u18 u_h u19); let u21 := R.transF2 (R.symm 1 7 u20) u10; let u22 := R.transF2 (R.symm 1 7 u20) u3; let u23 := of_f (fun u_h => c1457 u_h u21 u22); let u24 := R.transF1 (R.symm 9 14 a1) u1; let u25 := R.symm 14 2 (r4_2 hr1392 (R.symmF u2) (R.symmF u24) (R.symmF u12) (R.symmF u15) (R.symmF u6)); R.transC u23 (R.symm 2 14 u25) u11
  have c1490 : R.eq 4 12 = false → R.eq 9 14 = true → False := fun a0 a1 => let u0 := hm1383; let u1 := hm1389; let u2 := hm1390; let u3 := hm1397; let u4 := hm1398; let u5 := hm1405; let u6 := hm1410; let u7 := hm1416; let u8 := hm1428; let u9 := hm1439; let u10 := hm1441; let u11 := hm1442; let u12 := hm1449; let u13 := of_t (fun u_h => c1489 u_h a1); let u14 := R.transF1 (R.symm 9 14 a1) u12; let u15 := R.transF2 (R.symm 9 14 a1) (R.symmF u1); let u16 := of_f (fun u_h => c1470 u_h a0 u15); let u17 := R.transF1 u16 u10; let u18 := R.transF2 (R.symm 4 8 u16) (R.symmF u8); let u19 := of_f (fun u_h => c1488 u17 u_h u18); let u20 := R.transF2 (R.symm 1 7 u19) u11; let u21 := R.transF2 (R.symm 1 7 u19) u6; let u22 := of_f (fun u_h => c1457 u_h u20 u21); let u23 := R.transF1 (R.symm 0 14 u22) (R.symmF u4); let u24 := r4_4 hr1367 u3 u23 a0 u6 (R.symmF u1); let u25 := R.transF1 (R.symm 1 7 u19) (R.symmF u0); let u26 := R.transF2 (R.symm 7 12 u24) u13; hr1382 u6 u26 (R.symmF u25) (R.symmF u5) (R.symmF u14) (R.symmF u2)
  have c1491 : R.eq 9 14 = true → False := fun a0 => let u0 := hm1381; let u1 := hm1389; let u2 := hm1390; let u3 := hm1397; let u4 := hm1412; let u5 := hm1415; let u6 := hm1420; let u7 := hm1421; let u8 := hm1435; let u9 := hm1439; let u10 := hm1441; let u11 := hm1448; let u12 := hm1449; let u13 := of_f (fun u_h => c1490 u_h a0); let u14 := R.transF2 (R.symm 4 12 u13) u1; let u15 := R.transF1 (R.symm 4 12 u13) (R.symmF u4); let u16 := R.transF2 (R.symm 4 12 u13) (R.symmF u9); let u17 := R.transF1 (R.symm 4 12 u13) (R.symmF u3); let u18 := of_f (fun u_h => c1480 u16 u14 u_h); let u19 := r4_4 hr1385 (R.symmF u5) (R.symmF u17) (R.symmF u15) u8 u6; let u20 := R.transF1 (R.symm 8 13 u18) u10; let u21 := R.transF1 (R.symm 8 13 u18) (R.symmF u0); let u22 := R.transF2 (R.symm 2 9 u19) (R.symmF u12); let u23 := R.transF2 (R.symm 2 9 u19) u21; c1454 u20 u22 u23
  have c1492 : R.eq 4 12 = true → R.eq 9 12 = false → False := fun a0 a1 => let u0 := hm1381; let u1 := hm1389; let u2 := hm1390; let u3 := hm1397; let u4 := hm1415; let u5 := hm1420; let u6 := hm1421; let u7 := hm1435; let u8 := hm1439; let u9 := hm1441; let u10 := hm1448; let u11 := hm1449; let u12 := R.transF2 (R.symm 4 12 a0) u1; let u13 := R.transF2 (R.symm 4 12 a0) (R.symmF u8); let u14 := R.transF1 (R.symm 4 12 a0) (R.symmF u3); let u15 := of_f (fun u_h => c1480 u13 u12 u_h); let u16 := r4_4 hr1385 (R.symmF u4) (R.symmF u14) (R.symmF a1) u7 u5; let u17 := R.transF1 (R.symm 8 13 u15) u9; let u18 := R.transF1 (R.symm 8 13 u15) (R.symmF u0); let u19 := R.transF2 (R.symm 2 9 u16) (R.symmF u11); let u20 := R.transF2 (R.symm 2 9 u16) u18; c1454 u17 u19 u20
  have c1494 : R.eq 1 14 = true → R.eq 2 9 = false → False := fun a0 a1 => let u0 := hm1410; let u1 := hm1420; let u2 := hm1421; let u3 := hm1435; let u4 := of_t (fun u_h => c1491 u_h); let u5 := R.transF2 (R.symm 1 14 a0) (R.symmF u0); let u6 := R.transF2 (R.symm 1 14 a0) (R.symmF u4); hr1379 u2 u5 u6 u3 a1 u1
  have c1495 : R.eq 9 12 = true → False := fun a0 => let u0 := hm1381; let u1 := hm1389; let u2 := hm1391; let u3 := hm1394; let u4 := hm1397; let u5 := hm1398; let u6 := hm1410; let u7 := hm1412; let u8 := hm1415; let u9 := hm1420; let u10 := hm1423; let u11 := hm1441; let u12 := hm1443; let u13 := R.transF1 (R.symm 9 12 a0) u9; let u14 := R.transF1 a0 u8; let u15 := R.transF1 (R.symm 9 12 a0) u7; let u16 := r4_1 hr1367 u4 u15 u6 u13 (R.symmF u1); let u17 := of_t (fun u_h => c1494 u_h u14); let u18 := R.transF1 (R.symm 4 14 u16) u5; let u19 := of_f (fun u_h => c1474 u_h u18 u17); let u20 := R.transF2 (R.symm 0 8 u19) u0; let u21 := R.transF2 (R.symm 0 8 u19) (R.symmF u3); hr1369 (R.symmF u2) (R.symmF u14) (R.symmF u20) (R.symmF u10) (R.symmF u21) (R.symmF u12)
  exact let u0 := hm1410; let u1 := hm1416; let u2 := hm1420; let u3 := hm1428; let u4 := hm1439; let u5 := hm1441; let u6 := hm1442; let u7 := of_t (fun u_h => c1491 u_h); let u8 := of_t (fun u_h => c1495 u_h); let u9 := of_t (fun u_h => c1492 u_h u8); let u10 := of_f (fun u_h => c1470 u_h u9 u8); let u11 := R.transF1 u10 u5; let u12 := R.transF2 (R.symm 4 8 u10) (R.symmF u3); let u13 := of_f (fun u_h => c1488 u11 u_h u12); let u14 := R.transF2 (R.symm 1 7 u13) u6; let u15 := R.transF2 (R.symm 1 7 u13) u0; let u16 := R.transF2 (R.symm 1 7 u13) u2; let u17 := of_f (fun u_h => c1457 u_h u14 u15); let u18 := of_f (fun u_h => c1475 u_h u11 u16); R.transC (R.symm 0 9 u18) u17 u7

theorem bad24_6 : ¬ PathGood 2 4 (codeToTourney 6 17190) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 6 17190 c
  have hm1382 : R.eq 9 14 = false := hm2_of hnomono 3 4 5 rfl
  have hm1390 : R.eq 5 9 = false := hm2_of hnomono 2 3 4 rfl
  have hm1420 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm1373 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm1388 : R.eq 12 14 = false := R.symmF (hm2_of hnomono 4 5 2 rfl)
  have hm1450 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm1367 : R.eq 8 14 = false := hm2_of hnomono 2 4 5 rfl
  have hm1408 : R.eq 13 14 = false := R.symmF (hm2_of hnomono 4 5 3 rfl)
  have hm1437 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm1369 : R.eq 11 14 = false := R.symmF (hm2_of hnomono 4 5 1 rfl)
  have hm1394 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm1374 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm1402 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm1446 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm1451 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm1384 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm1412 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm1417 : R.eq 7 9 = false := R.symmF (hm2_of hnomono 3 4 1 rfl)
  have hm1432 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm1433 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm1444 : R.eq 9 13 = false := R.symmF (hm2_of hnomono 5 3 4 rfl)
  have hm1435 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm1413 : R.eq 6 9 = false := R.symmF (hm2_of hnomono 3 4 0 rfl)
  have hm1423 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm1428 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm1430 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hr1392 : R.eq 2 5 = false → R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 9 = false → R.eq 5 14 = false → R.eq 9 14 = false → False := hr4_of hnorain 1 2 3 4 5 rfl
  have hr1393 : R.eq 14 12 = false → R.eq 14 5 = false → R.eq 14 4 = false → R.eq 12 5 = false → R.eq 12 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 4 5 2 3 1 rfl
  have hr1396 : R.eq 1 8 = false → R.eq 1 14 = false → R.eq 1 13 = false → R.eq 8 14 = false → R.eq 8 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 0 2 4 5 3 rfl
  have hr1398 : R.eq 9 14 = false → R.eq 9 11 = false → R.eq 9 2 = false → R.eq 14 11 = false → R.eq 14 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 3 4 5 1 2 rfl
  have hr1434 : R.eq 9 14 = false → R.eq 9 11 = false → R.eq 9 0 = false → R.eq 14 11 = false → R.eq 14 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 3 4 5 1 0 rfl
  have hr1445 : R.eq 13 4 = false → R.eq 13 2 = false → R.eq 13 8 = false → R.eq 4 2 = false → R.eq 4 8 = false → R.eq 2 8 = false → False := hr4_of hnorain 5 3 1 2 4 rfl
  have hr1448 : R.eq 2 8 = false → R.eq 2 14 = false → R.eq 2 13 = false → R.eq 8 14 = false → R.eq 8 13 = false → R.eq 14 13 = false → False := hr4_of hnorain 1 2 4 5 3 rfl
  have hr1401 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 0 = false → R.eq 9 7 = false → R.eq 9 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 5 3 4 1 0 rfl
  have hr1404 : R.eq 13 9 = false → R.eq 13 6 = false → R.eq 13 1 = false → R.eq 9 6 = false → R.eq 9 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 5 3 4 0 2 rfl
  have hr1377 : R.eq 13 9 = false → R.eq 13 7 = false → R.eq 13 2 = false → R.eq 9 7 = false → R.eq 9 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 5 3 4 1 2 rfl
  have c1456 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm1382; let u1 := hm1390; let u2 := hm1420; hr1392 u2 a0 a1 u1 a2 u0
  have c1457 : R.eq 4 12 = false → R.eq 4 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm1373; let u1 := hm1388; let u2 := hm1450; hr1393 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c1459 : R.eq 1 13 = false → R.eq 1 14 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm1367; let u1 := hm1408; let u2 := hm1437; hr1396 u2 a1 a0 u0 a2 (R.symmF u1)
  have c1461 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm1369; let u1 := hm1382; let u2 := hm1394; hr1398 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c1481 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm1369; let u1 := hm1374; let u2 := hm1382; hr1434 u2 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c1488 : R.eq 2 13 = false → R.eq 4 8 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm1402; let u1 := hm1446; let u2 := hm1451; hr1445 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c1490 : R.eq 2 13 = false → R.eq 2 14 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm1367; let u1 := hm1408; let u2 := hm1451; hr1448 u2 a1 a0 u0 a2 (R.symmF u1)
  have c1492 : R.eq 5 14 = true → R.eq 2 9 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm1374; let u1 := hm1384; let u2 := hm1408; let u3 := hm1412; let u4 := hm1417; let u5 := hm1420; let u6 := hm1432; let u7 := hm1433; let u8 := hm1437; let u9 := hm1444; let u10 := hm1451; let u11 := R.transF1 (R.symm 5 14 a0) u5; let u12 := of_f (fun u_h => c1490 u_h u11 a2); let u13 := R.transF1 (R.symm 5 14 a0) u1; let u14 := of_f (fun u_h => c1461 a1 u11 u_h); let u15 := R.transF1 (R.symm 2 13 u12) (R.symmF u7); let u16 := of_f (fun u_h => c1459 u_h u13 a2); let u17 := R.transF1 u14 u0; let u18 := R.symm 13 0 (r4_2 hr1401 (R.symmF u9) (R.symmF u15) (R.symmF u4) (R.symmF u17) (R.symmF u6)); R.transC u18 (R.symm 1 13 u16) u3
  have c1496 : R.eq 5 14 = true → R.eq 8 13 = false → False := fun a0 a1 => let u0 := hm1420; let u1 := hm1444; let u2 := hm1451; let u3 := of_f (fun u_h => c1492 a0 u_h a1); let u4 := R.transF2 (R.symm 2 9 u3) u1; let u5 := of_f (fun u_h => c1490 u4 u_h a1); R.transC u5 (R.symm 5 14 a0) u0
  have c1497 : R.eq 2 9 = true → R.eq 8 13 = false → False := fun a0 a1 => let u0 := hm1402; let u1 := hm1435; let u2 := hm1444; let u3 := hm1446; let u4 := hm1450; let u5 := hm1451; let u6 := of_t (fun u_h => c1496 u_h a1); let u7 := R.transF2 (R.symm 2 9 a0) u2; let u8 := of_f (fun u_h => c1488 u7 u_h a1); let u9 := R.transF2 (R.symm 4 8 u8) u1; let u10 := of_f (fun u_h => c1457 u9 u_h u6); let u11 := R.transF1 (R.symm 4 14 u10) u0; c1490 u7 u11 a1
  have c1498 : R.eq 8 13 = false → False := fun a0 => let u0 := hm1402; let u1 := hm1408; let u2 := hm1420; let u3 := hm1435; let u4 := hm1446; let u5 := hm1450; let u6 := hm1451; let u7 := of_t (fun u_h => c1496 u_h a0); let u8 := of_t (fun u_h => c1497 u_h a0); let u9 := of_f (fun u_h => c1456 u8 u_h u7); let u10 := R.transF2 (R.symm 2 14 u9) (R.symmF u1); let u11 := R.transF1 (R.symm 2 14 u9) (R.symmF u0); let u12 := of_f (fun u_h => c1488 u10 u_h a0); let u13 := of_f (fun u_h => c1457 u_h u11 u7); R.transC (R.symm 4 8 u12) u13 u3
  exact let u0 := hm1394; let u1 := hm1408; let u2 := hm1412; let u3 := hm1413; let u4 := hm1417; let u5 := hm1423; let u6 := hm1428; let u7 := hm1430; let u8 := hm1432; let u9 := hm1433; let u10 := hm1437; let u11 := hm1444; let u12 := hm1451; let u13 := of_f (fun u_h => c1498 u_h); let u14 := R.transF1 (R.symm 8 13 u13) u10; let u15 := R.transF1 (R.symm 8 13 u13) u5; let u16 := R.transF1 (R.symm 8 13 u13) u12; let u17 := R.transF1 (R.symm 8 13 u13) u6; let u18 := R.symm 9 1 (r4_4 hr1404 (R.symmF u11) (R.symmF u15) (R.symmF u14) (R.symmF u3) (R.symmF u7)); let u19 := R.symm 9 2 (r4_4 hr1377 (R.symmF u11) (R.symmF u17) (R.symmF u16) (R.symmF u4) (R.symmF u9)); let u20 := R.transF1 (R.symm 1 9 u18) u2; let u21 := R.transF2 u19 u0; let u22 := R.symm 13 0 (r4_2 hr1401 (R.symmF u11) (R.symmF u17) (R.symmF u4) (R.symmF u20) (R.symmF u8)); let u23 := of_f (fun u_h => c1481 u20 u_h u21); R.transC (R.symm 0 13 u22) u23 u1

theorem bad24_7 : ¬ PathGood 2 4 (codeToTourney 7 32784) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 32784 c
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4058 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4079 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm4016 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4134 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm3994 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4008 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4009 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4073 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4053 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4006 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4097 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4135 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4024 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4078 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4105 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4057 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4127 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4049 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4087 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4037 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4003 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4027 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4036 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4042 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4054 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4061 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4088 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4095 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4111 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4119 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4120 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4015 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4084 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm4062 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4048 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm3999 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4002 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4075 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4094 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4115 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4012 : R.eq 15 20 = false → R.eq 15 14 = false → R.eq 15 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 0 6 5 4 2 rfl
  have hr4021 : R.eq 5 1 = false → R.eq 5 15 = false → R.eq 5 20 = false → R.eq 1 15 = false → R.eq 1 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 3 2 0 6 5 rfl
  have hr4028 : R.eq 2 4 = false → R.eq 2 3 = false → R.eq 2 15 = false → R.eq 4 3 = false → R.eq 4 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 2 1 3 0 6 rfl
  have hr4041 : R.eq 4 5 = false → R.eq 4 1 = false → R.eq 4 15 = false → R.eq 5 1 = false → R.eq 5 15 = false → R.eq 1 15 = false → False := hr4_of hnorain 1 3 2 0 6 rfl
  have hr4051 : R.eq 15 20 = false → R.eq 15 14 = false → R.eq 15 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 0 6 5 4 3 rfl
  have hr4052 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr4063 : R.eq 15 19 = false → R.eq 15 9 = false → R.eq 15 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 0 6 4 3 2 rfl
  have hr4068 : R.eq 1 15 = false → R.eq 1 20 = false → R.eq 1 14 = false → R.eq 15 20 = false → R.eq 15 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 2 0 6 5 4 rfl
  have hr4086 : R.eq 5 2 = false → R.eq 5 0 = false → R.eq 5 15 = false → R.eq 2 0 = false → R.eq 2 15 = false → R.eq 0 15 = false → False := hr4_of hnorain 3 2 1 0 6 rfl
  have hr4089 : R.eq 2 0 = false → R.eq 2 15 = false → R.eq 2 20 = false → R.eq 0 15 = false → R.eq 0 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 2 1 0 6 5 rfl
  have hr4098 : R.eq 20 11 = false → R.eq 20 4 = false → R.eq 20 5 = false → R.eq 11 4 = false → R.eq 11 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 6 5 1 3 2 rfl
  have hr4112 : R.eq 8 2 = false → R.eq 8 0 = false → R.eq 8 15 = false → R.eq 2 0 = false → R.eq 2 15 = false → R.eq 0 15 = false → False := hr4_of hnorain 4 2 1 0 6 rfl
  have hr4147 : R.eq 7 4 = false → R.eq 7 3 = false → R.eq 7 15 = false → R.eq 4 3 = false → R.eq 4 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 4 1 3 0 6 rfl
  have hr4035 : R.eq 15 18 = false → R.eq 15 5 = false → R.eq 15 2 = false → R.eq 18 5 = false → R.eq 18 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 0 6 3 2 1 rfl
  have hr4010 : R.eq 14 7 = false → R.eq 14 4 = false → R.eq 14 5 = false → R.eq 7 4 = false → R.eq 7 5 = false → R.eq 4 5 = false → False := hr4_of hnorain 5 4 1 3 2 rfl
  have hr4133 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 4 = false → R.eq 12 2 = false → R.eq 12 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 5 2 1 3 rfl
  have hr4004 : R.eq 8 1 = false → R.eq 8 15 = false → R.eq 8 20 = false → R.eq 1 15 = false → R.eq 1 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 4 2 0 6 5 rfl
  have hr4130 : R.eq 4 3 = false → R.eq 4 15 = false → R.eq 4 20 = false → R.eq 3 15 = false → R.eq 3 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 1 3 0 6 5 rfl
  have hr4138 : R.eq 10 15 = false → R.eq 10 19 = false → R.eq 10 7 = false → R.eq 15 19 = false → R.eq 15 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 0 6 4 1 rfl
  have hr4141 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4143 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 4 = false → R.eq 8 2 = false → R.eq 8 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 4 2 1 3 rfl
  have hr4019 : R.eq 10 15 = false → R.eq 10 19 = false → R.eq 10 8 = false → R.eq 15 19 = false → R.eq 15 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 0 6 4 2 rfl
  have hr3997 : R.eq 14 6 = false → R.eq 14 15 = false → R.eq 14 18 = false → R.eq 6 15 = false → R.eq 6 18 = false → R.eq 15 18 = false → False := hr4_of hnorain 5 4 0 6 3 rfl
  have hr4007 : R.eq 3 15 = false → R.eq 3 19 = false → R.eq 3 8 = false → R.eq 15 19 = false → R.eq 15 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 3 0 6 4 2 rfl
  have c4155 : R.eq 8 15 = false → R.eq 14 15 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4058; let u2 := hm4079; hr4012 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4157 : R.eq 1 20 = false → R.eq 5 15 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4079; let u2 := hm4134; hr4021 (R.symmF u2) a1 a2 u0 a0 u1
  have c4160 : R.eq 2 3 = false → R.eq 2 15 = false → R.eq 4 15 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4008; let u2 := hm4009; hr4028 u1 a0 a1 (R.symmF u0) a2 u2
  have c4167 : R.eq 1 4 = false → R.eq 4 15 = false → R.eq 5 15 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4073; let u2 := hm4134; hr4041 u1 (R.symmF a0) a1 (R.symmF u2) a2 u0
  have c4174 : R.eq 9 15 = false → R.eq 14 15 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4053; let u2 := hm4079; hr4051 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4175 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4097; let u2 := hm4135; hr4052 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4179 : R.eq 5 15 = false → R.eq 9 15 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4078; let u2 := hm4105; hr4063 u0 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c4184 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4016; let u2 := hm4079; hr4068 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4197 : R.eq 0 5 = false → R.eq 2 15 = false → R.eq 5 15 = false → False := fun a0 a1 a2 => let u0 := hm4057; let u1 := hm4097; let u2 := hm4127; hr4086 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4198 : R.eq 0 20 = false → R.eq 2 15 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4057; let u1 := hm4079; let u2 := hm4127; hr4089 (R.symmF u0) a1 a2 u2 a0 u1
  have c4204 : R.eq 4 20 = false → R.eq 5 11 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4049; let u1 := hm4073; let u2 := hm4087; hr4098 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4216 : R.eq 0 8 = false → R.eq 2 15 = false → R.eq 8 15 = false → False := fun a0 a1 a2 => let u0 := hm4037; let u1 := hm4057; let u2 := hm4127; hr4112 (R.symmF u0) (R.symmF a0) a2 (R.symmF u1) a1 u2
  have c4227 : R.eq 3 7 = false → R.eq 3 19 = false → R.eq 7 15 = false → False := fun a0 _ a2 => let u0 := hm3994; let u1 := hm3998; let u2 := hm4003; let u3 := hm4008; let u4 := hm4009; let u5 := hm4016; let u6 := hm4027; let u7 := hm4036; let u8 := hm4042; let u9 := hm4053; let u10 := hm4054; let u11 := hm4058; let u12 := hm4061; let u13 := hm4073; let u14 := hm4078; let u15 := hm4079; let u16 := hm4088; let u17 := hm4095; let u18 := hm4097; let u19 := hm4105; let u20 := hm4111; let u21 := hm4119; let u22 := hm4120; let u23 := hm4127; let u24 := hm4134; let u25 := r4_4 hr4147 (R.symmF u7) (R.symmF a0) a2 (R.symmF u0) u4; let u26 := R.transF1 (R.symm 4 15 u25) u3; let u27 := R.transF1 (R.symm 4 15 u25) (R.symmF u13); let u28 := R.transF2 (R.symm 4 15 u25) u15; let u29 := R.symm 18 2 (r4_4 hr4035 u8 (R.symmF u27) (R.symmF u26) (R.symmF u12) (R.symmF u18)); let u30 := of_f (fun u_h => c4197 u_h u26 u27); let u31 := R.transF2 (R.symm 0 5 u30) (R.symmF u24); let u32 := R.transF2 u30 u2; let u33 := R.transF2 u30 u17; let u34 := of_f (fun u_h => c4204 u28 u33 u_h); let u35 := R.transF2 (R.symm 5 20 u34) (R.symmF u1); let u36 := R.transF1 (R.symm 5 20 u34) (R.symmF u12); let u37 := R.symm 14 4 (r4_1 hr4010 (R.symmF u22) (R.symmF u35) (R.symmF u7) (R.symmF u32) u13); let u38 := R.transF2 (R.symm 2 18 u29) u36; let u39 := R.symm 12 4 (r4_4 hr4133 (R.symmF u10) (R.symmF u38) (R.symmF u28) (R.symmF u16) u3); let u40 := of_f (fun u_h => c4198 u_h u26 u38); let u41 := R.trans 12 4 14 (R.symm 4 12 u39) u37; let u42 := R.transF1 (R.symm 0 20 u40) (R.symmF u31); let u43 := R.transF1 (R.symm 12 14 u41) u21; let u44 := of_f (fun u_h => c4184 u43 u42 u_h); let u45 := R.transF1 (R.symm 14 15 u44) u11; let u46 := R.transF1 (R.symm 14 15 u44) u9; let u47 := r4_2 hr4004 (R.symmF u6) u45 u5 u42 u15; let u48 := of_f (fun u_h => c4179 u27 u46 u_h); let u49 := R.transF1 (R.symm 8 20 u47) (R.symmF u20); R.transC (R.symm 5 19 u48) u34 u49
  have c4230 : R.eq 3 20 = false → R.eq 4 15 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4009; let u2 := hm4079; hr4130 (R.symmF u0) a1 a2 u1 a0 u2
  have c4233 : R.eq 2 20 = false → R.eq 4 12 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4054; let u2 := hm4088; hr4133 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4236 : R.eq 7 10 = false → R.eq 10 19 = false → R.eq 7 15 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4024; let u2 := hm4084; hr4138 u2 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u0)
  have c4239 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4053; let u2 := hm4062; hr4141 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4241 : R.eq 2 19 = false → R.eq 4 8 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4037; let u2 := hm4111; hr4143 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4252 : R.eq 18 20 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4009; let u1 := hm4037; let u2 := hm4042; let u3 := hm4048; let u4 := hm4053; let u5 := hm4058; let u6 := hm4061; let u7 := hm4078; let u8 := hm4079; let u9 := hm4095; let u10 := hm4097; let u11 := hm4105; let u12 := hm4111; let u13 := hm4127; let u14 := R.transF1 (R.symm 18 20 a0) u3; let u15 := R.transF1 (R.symm 18 20 a0) u6; let u16 := R.transF1 (R.symm 19 20 a1) u12; let u17 := R.transF1 (R.symm 19 20 a1) u11; let u18 := of_f (fun u_h => c4239 u_h u14 u17); let u19 := R.transF2 u18 u0; let u20 := of_f (fun u_h => c4155 u_h u19 u16); let u21 := of_f (fun u_h => c4174 u_h u19 u17); let u22 := R.transF1 (R.symm 8 15 u20) u1; let u23 := R.transF1 (R.symm 9 15 u21) u7; let u24 := R.symm 18 2 (r4_4 hr4035 u2 (R.symmF u23) (R.symmF u22) (R.symmF u6) (R.symmF u10)); let u25 := of_f (fun u_h => c4197 u_h u22 u23); let u26 := R.transF2 (R.symm 2 18 u24) (R.symmF u3); let u27 := R.transF2 u25 u9; let u28 := of_f (fun u_h => c4160 u26 u22 u_h); let u29 := of_f (fun u_h => c4204 u_h u27 u15); R.transC (R.symm 4 15 u28) u29 u8
  have c4253 : R.eq 14 15 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm3994; let u1 := hm3999; let u2 := hm4003; let u3 := hm4008; let u4 := hm4009; let u5 := hm4016; let u6 := hm4024; let u7 := hm4027; let u8 := hm4058; let u9 := hm4073; let u10 := hm4079; let u11 := hm4084; let u12 := hm4097; let u13 := hm4105; let u14 := hm4111; let u15 := hm4120; let u16 := hm4127; let u17 := hm4134; let u18 := R.transF1 a0 u4; let u19 := R.transF1 (R.symm 14 15 a0) u15; let u20 := R.transF1 (R.symm 14 15 a0) u8; let u21 := R.transF1 (R.symm 19 20 a1) u13; let u22 := R.transF1 (R.symm 19 20 a1) u14; let u23 := of_f (fun u_h => c4239 u18 u_h u21); let u24 := R.transF1 a1 u1; let u25 := r4_4 hr4004 (R.symmF u7) u20 u22 u5 u10; let u26 := R.transF1 (R.symm 3 20 u23) (R.symmF u0); let u27 := of_f (fun u_h => c4236 u_h u24 u19); let u28 := R.symm 10 8 (r4_2 hr4019 u11 u24 u6 (R.symmF u20) (R.symmF u14)); let u29 := R.transF2 (R.symm 1 20 u25) (R.symmF u26); let u30 := R.transF1 (R.symm 7 10 u27) u2; let u31 := R.transF1 u28 u30; let u32 := of_f (fun u_h => c4216 u31 u_h u20); let u33 := R.transF1 (R.symm 2 15 u32) (R.symmF u3); let u34 := R.transF1 (R.symm 2 15 u32) (R.symmF u12); c4167 u29 u33 u34
  have c4254 : R.eq 19 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4003; let u2 := hm4036; let u3 := hm4037; let u4 := hm4042; let u5 := hm4048; let u6 := hm4053; let u7 := hm4058; let u8 := hm4061; let u9 := hm4073; let u10 := hm4078; let u11 := hm4079; let u12 := hm4097; let u13 := hm4105; let u14 := hm4111; let u15 := hm4119; let u16 := hm4120; let u17 := hm4127; let u18 := hm4134; let u19 := of_t (fun u_h => c4253 u_h a0); let u20 := of_t (fun u_h => c4252 u_h a0); let u21 := R.transF1 (R.symm 19 20 a0) u13; let u22 := of_f (fun u_h => c4174 u_h u19 u21); let u23 := R.transF1 (R.symm 9 15 u22) u10; let u24 := R.transF1 (R.symm 19 20 a0) u14; let u25 := of_f (fun u_h => c4155 u_h u19 u24); let u26 := R.transF1 (R.symm 8 15 u25) u3; let u27 := R.symm 18 2 (r4_4 hr4035 u4 (R.symmF u23) (R.symmF u26) (R.symmF u8) (R.symmF u12)); let u28 := of_f (fun u_h => c4197 u_h u26 u23); let u29 := R.transF2 (R.symm 2 18 u27) u20; let u30 := R.transF2 (R.symm 2 18 u27) (R.symmF u5); let u31 := R.transF2 (R.symm 0 5 u28) (R.symmF u18); let u32 := R.transF2 u28 u1; let u33 := of_f (fun u_h => c4198 u_h u26 u29); let u34 := of_f (fun u_h => c4160 u30 u26 u_h); let u35 := R.transF1 (R.symm 0 20 u33) (R.symmF u31); let u36 := R.transF2 (R.symm 4 15 u34) u11; let u37 := of_f (fun u_h => c4157 u35 u23 u_h); let u38 := of_f (fun u_h => c4184 u_h u35 u19); let u39 := of_f (fun u_h => c4233 u29 u_h u36); let u40 := R.transF2 (R.symm 5 20 u37) (R.symmF u0); let u41 := R.transF1 (R.symm 1 14 u38) (R.symmF u15); let u42 := R.symm 14 4 (r4_1 hr4010 (R.symmF u16) (R.symmF u40) (R.symmF u2) (R.symmF u32) u9); R.transC (R.symm 4 12 u39) u42 u41
  have c4255 : R.eq 8 20 = false → R.eq 5 15 = false → R.eq 14 15 = false → R.eq 18 20 = false → False := fun a0 a1 a2 a3 => let u0 := hm3998; let u1 := hm4003; let u2 := hm4036; let u3 := hm4037; let u4 := hm4042; let u5 := hm4048; let u6 := hm4058; let u7 := hm4061; let u8 := hm4073; let u9 := hm4079; let u10 := hm4095; let u11 := hm4097; let u12 := hm4119; let u13 := hm4120; let u14 := hm4127; let u15 := hm4134; let u16 := of_f (fun u_h => c4155 u_h a2 a0); let u17 := R.transF1 (R.symm 8 15 u16) u3; let u18 := of_f (fun u_h => c4197 u_h u17 a1); let u19 := R.transF2 u18 u1; let u20 := R.transF2 u18 u10; let u21 := R.symm 18 2 (r4_4 hr4035 u4 (R.symmF a1) (R.symmF u17) (R.symmF u7) (R.symmF u11)); let u22 := R.transF2 (R.symm 0 5 u18) (R.symmF u15); let u23 := R.transF2 (R.symm 2 18 u21) a3; let u24 := R.transF2 (R.symm 2 18 u21) (R.symmF u5); let u25 := of_f (fun u_h => c4160 u24 u17 u_h); let u26 := R.transF2 (R.symm 4 15 u25) u9; let u27 := of_f (fun u_h => c4233 u23 u_h u26); let u28 := of_f (fun u_h => c4204 u26 u20 u_h); let u29 := R.transF2 (R.symm 5 20 u28) (R.symmF u0); let u30 := R.symm 14 4 (r4_1 hr4010 (R.symmF u13) (R.symmF u29) (R.symmF u2) (R.symmF u19) u8); let u31 := R.trans 12 4 14 (R.symm 4 12 u27) u30; let u32 := R.transF1 (R.symm 12 14 u31) u12; let u33 := of_f (fun u_h => c4184 u32 u_h a2); let u34 := R.transF1 (R.symm 1 20 u33) u22; c4198 u34 u17 u23
  have c4256 : R.eq 3 20 = true → R.eq 0 9 = false → R.eq 5 15 = false → R.eq 14 15 = false → False := fun a0 _ a2 a3 => let u0 := hm3998; let u1 := hm4003; let u2 := hm4008; let u3 := hm4027; let u4 := hm4036; let u5 := hm4037; let u6 := hm4048; let u7 := hm4073; let u8 := hm4079; let u9 := hm4097; let u10 := hm4119; let u11 := hm4120; let u12 := hm4127; let u13 := hm4134; let u14 := R.transF1 (R.symm 3 20 a0) (R.symmF u6); let u15 := of_f (fun u_h => c4255 u_h a2 a3 u14); let u16 := R.transF1 (R.symm 8 20 u15) u3; let u17 := R.transF1 (R.symm 8 20 u15) u5; let u18 := of_f (fun u_h => c4157 u16 a2 u_h); let u19 := R.transF2 (R.symm 5 20 u18) (R.symmF u0); let u20 := R.transF1 (R.symm 5 20 u18) u7; let u21 := of_f (fun u_h => c4184 u_h u16 a3); let u22 := of_f (fun u_h => c4233 u17 u_h u20); let u23 := R.transF1 (R.symm 1 14 u21) (R.symmF u10); let u24 := R.transF1 u22 u10; let u25 := R.transF2 (R.symm 4 12 u22) u23; let u26 := R.symm 7 5 (r4_4 hr4010 (R.symmF u11) (R.symmF u25) (R.symmF u19) (R.symmF u4) u7); let u27 := R.transF1 u26 u1; let u28 := of_f (fun u_h => c4197 u27 u_h a2); let u29 := R.transF1 (R.symm 2 15 u28) (R.symmF u2); c4167 u24 u29 a2
  have c4257 : R.eq 8 20 = true → R.eq 5 15 = false → R.eq 18 19 = false → False := fun a0 a1 _ => let u0 := hm3994; let u1 := hm3998; let u2 := hm4003; let u3 := hm4008; let u4 := hm4027; let u5 := hm4036; let u6 := hm4053; let u7 := hm4073; let u8 := hm4078; let u9 := hm4079; let u10 := hm4097; let u11 := hm4105; let u12 := hm4120; let u13 := hm4127; let u14 := hm4134; let u15 := of_t (fun u_h => c4254 u_h); let u16 := R.transF1 (R.symm 8 20 a0) u4; let u17 := of_f (fun u_h => c4157 u16 a1 u_h); let u18 := R.transF1 (R.symm 5 20 u17) (R.symmF u8); let u19 := R.transF2 (R.symm 5 20 u17) (R.symmF u15); let u20 := of_f (fun u_h => c4179 a1 u_h u19); let u21 := R.transF1 u20 u13; let u22 := R.transF1 (R.symm 9 15 u20) (R.symmF u6); let u23 := of_t (fun u_h => c4256 u_h u21 a1 u22); let u24 := of_f (fun u_h => c4239 u_h u23 u18); let u25 := R.transF2 (R.symm 5 20 u17) (R.symmF u1); let u26 := R.transF1 (R.symm 5 20 u17) u7; let u27 := of_f (fun u_h => c4230 u23 u_h u26); let u28 := R.transF1 (R.symm 4 15 u27) u3; let u29 := of_f (fun u_h => c4197 u_h u28 a1); let u30 := R.transF1 (R.symm 3 14 u24) (R.symmF u0); let u31 := R.symm 7 5 (r4_4 hr4010 (R.symmF u12) (R.symmF u30) (R.symmF u25) (R.symmF u5) u7); R.transC u29 u31 u2
  have c4258 : R.eq 14 15 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4002; let u1 := hm4037; let u2 := hm4042; let u3 := hm4048; let u4 := hm4053; let u5 := hm4058; let u6 := hm4061; let u7 := hm4075; let u8 := hm4078; let u9 := hm4079; let u10 := hm4094; let u11 := hm4095; let u12 := hm4097; let u13 := hm4115; let u14 := hm4127; let u15 := hm4135; let u16 := of_f (fun u_h => c4174 u_h a0 a1); let u17 := R.transF1 u16 u14; let u18 := R.transF1 (R.symm 9 15 u16) u8; let u19 := of_t (fun u_h => c4256 u_h u17 u18 a0); let u20 := of_f (fun u_h => c4239 u_h u19 a1); let u21 := R.transF2 u20 u3; let u22 := r4_4 hr3997 (R.symmF u0) a0 u21 u7 u2; let u23 := R.transF2 u22 u10; let u24 := of_t (fun u_h => c4257 u_h u18 u23); let u25 := of_f (fun u_h => c4255 u24 u18 a0 u_h); let u26 := of_f (fun u_h => c4155 u_h a0 u24); let u27 := R.transF1 (R.symm 18 20 u25) u6; let u28 := R.transF1 (R.symm 8 15 u26) u1; let u29 := of_f (fun u_h => c4197 u_h u28 u18); let u30 := R.transF2 u29 u11; let u31 := of_f (fun u_h => c4204 u_h u30 u27); let u32 := R.transF2 (R.symm 4 20 u31) (R.symmF u9); let u33 := of_f (fun u_h => c4160 u_h u28 u32); let u34 := R.transF2 (R.symm 2 3 u33) u19; let u35 := R.transF2 (R.symm 2 3 u33) u13; c4175 u35 u34 u27
  have c4259 : R.eq 9 20 = false → False := fun a0 => let u0 := hm3994; let u1 := hm4003; let u2 := hm4009; let u3 := hm4024; let u4 := hm4053; let u5 := hm4058; let u6 := hm4073; let u7 := hm4078; let u8 := hm4097; let u9 := hm4105; let u10 := hm4111; let u11 := hm4120; let u12 := hm4127; let u13 := of_t (fun u_h => c4254 u_h); let u14 := of_f (fun u_h => c4258 u_h a0); let u15 := R.transF1 u14 u2; let u16 := R.transF1 (R.symm 14 15 u14) u11; let u17 := R.transF1 (R.symm 14 15 u14) u5; let u18 := R.transF1 (R.symm 14 15 u14) u4; let u19 := of_f (fun u_h => c4239 u15 u_h a0); let u20 := R.transF2 (R.symm 3 20 u19) (R.symmF u13); let u21 := of_f (fun u_h => c4227 u_h u20 u16); let u22 := r4_2 hr4007 u2 u20 u3 (R.symmF u17) (R.symmF u10); let u23 := R.transF1 u21 u1; let u24 := R.transF1 (R.symm 3 8 u22) u23; let u25 := R.transF1 (R.symm 3 8 u22) (R.symmF u0); let u26 := of_f (fun u_h => c4216 u24 u_h u17); let u27 := R.transF1 (R.symm 2 15 u26) (R.symmF u8); let u28 := of_f (fun u_h => c4179 u27 u18 u_h); let u29 := R.transF1 (R.symm 5 19 u28) u8; let u30 := R.transF1 (R.symm 5 19 u28) u6; c4241 u29 u25 u30
  have c4271 : R.eq 8 20 = true → False := fun a0 => let u0 := hm4027; let u1 := hm4037; let u2 := hm4073; let u3 := hm4078; let u4 := hm4079; let u5 := hm4097; let u6 := hm4115; let u7 := hm4134; let u8 := hm4135; let u9 := of_f (fun u_h => c4259 u_h); let u10 := R.transF1 (R.symm 9 20 u9) u3; let u11 := R.transF1 (R.symm 8 20 a0) u0; let u12 := R.transF1 (R.symm 8 20 a0) u1; let u13 := of_f (fun u_h => c4175 u_h u12 u10); let u14 := R.transF2 (R.symm 2 13 u13) (R.symmF u6); let u15 := of_f (fun u_h => c4157 u11 u_h u10); let u16 := R.transF1 (R.symm 5 15 u15) u5; let u17 := R.transF1 (R.symm 5 15 u15) u2; c4160 u14 u16 u17
  have c4273 : R.eq 2 3 = true → False := fun a0 => let u0 := hm4062; let u1 := hm4078; let u2 := hm4097; let u3 := hm4115; let u4 := hm4135; let u5 := of_f (fun u_h => c4259 u_h); let u6 := R.transF1 (R.symm 9 20 u5) u0; let u7 := R.transF1 (R.symm 9 20 u5) u1; let u8 := R.transF2 (R.symm 2 3 a0) u6; let u9 := R.transF2 (R.symm 2 3 a0) u3; c4175 u9 u8 u7
  have c4274 : R.eq 5 15 = true → False := fun a0 => let u0 := hm4073; let u1 := hm4097; let u2 := of_t (fun u_h => c4273 u_h); let u3 := R.transF1 (R.symm 5 15 a0) u1; let u4 := R.transF1 (R.symm 5 15 a0) u0; c4160 u2 u3 u4
  exact let u0 := hm4008; let u1 := hm4062; let u2 := hm4073; let u3 := hm4078; let u4 := hm4079; let u5 := hm4095; let u6 := hm4097; let u7 := hm4105; let u8 := hm4127; let u9 := of_f (fun u_h => c4259 u_h); let u10 := R.transF1 (R.symm 9 20 u9) u1; let u11 := R.transF2 (R.symm 9 20 u9) (R.symmF u4); let u12 := R.transF1 (R.symm 9 20 u9) u3; let u13 := of_t (fun u_h => c4271 u_h); let u14 := of_t (fun u_h => c4274 u_h); let u15 := of_f (fun u_h => c4179 u14 u11 u_h); let u16 := R.transF1 (R.symm 5 19 u15) u6; let u17 := R.transF1 (R.symm 5 19 u15) u2; let u18 := of_f (fun u_h => c4241 u16 u_h u17); let u19 := R.transF2 (R.symm 4 8 u18) u13; let u20 := of_f (fun u_h => c4204 u19 u_h u12); let u21 := of_f (fun u_h => c4230 u10 u_h u19); let u22 := R.transF1 u20 u5; let u23 := R.transF1 (R.symm 4 15 u21) u0; c4197 u22 u23 u14

theorem bad24_8 : ¬ PathGood 2 4 (codeToTourney 7 65537) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 65537 c
  have hm3996 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4061 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4063 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm3994 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm3999 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4125 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4049 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4131 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4028 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4038 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4002 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4094 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4118 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4039 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4074 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4098 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4021 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4057 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4080 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4135 : R.eq 0 16 = false := hm2_of hnomono 0 1 6 rfl
  have hm4014 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4019 : R.eq 15 16 = false := R.symmF (hm2_of hnomono 1 6 0 rfl)
  have hm4035 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4079 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4052 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4107 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4100 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4117 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4062 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4101 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4090 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4018 : R.eq 16 17 = false := hm2_of hnomono 1 6 2 rfl
  have hm4024 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4037 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4042 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4081 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4091 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4004 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4015 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4111 : R.eq 0 15 = false := R.symmF (hm2_of hnomono 6 0 1 rfl)
  have hr4010 : R.eq 11 16 = false → R.eq 11 18 = false → R.eq 11 5 = false → R.eq 16 18 = false → R.eq 16 5 = false → R.eq 18 5 = false → False := hr4_of hnorain 5 1 6 3 2 rfl
  have hr4026 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 5 4 0 1 rfl
  have hr4040 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 1 6 5 4 3 rfl
  have hr4045 : R.eq 8 2 = false → R.eq 8 16 = false → R.eq 8 20 = false → R.eq 2 16 = false → R.eq 2 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 4 2 1 6 5 rfl
  have hr4133 : R.eq 2 16 = false → R.eq 2 20 = false → R.eq 2 13 = false → R.eq 16 20 = false → R.eq 16 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 2 1 6 5 3 rfl
  have hr4036 : R.eq 5 2 = false → R.eq 5 16 = false → R.eq 5 20 = false → R.eq 2 16 = false → R.eq 2 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 3 2 1 6 5 rfl
  have hr4053 : R.eq 16 19 = false → R.eq 16 9 = false → R.eq 16 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 1 6 4 3 2 rfl
  have hr4058 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4064 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 4 3 2 1 rfl
  have hr4076 : R.eq 2 16 = false → R.eq 2 20 = false → R.eq 2 14 = false → R.eq 16 20 = false → R.eq 16 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 2 1 6 5 4 rfl
  have hr4084 : R.eq 3 0 = false → R.eq 3 16 = false → R.eq 3 19 = false → R.eq 0 16 = false → R.eq 0 19 = false → R.eq 16 19 = false → False := hr4_of hnorain 3 0 1 6 4 rfl
  have hr4085 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 16 = false → R.eq 8 2 = false → R.eq 8 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 5 4 2 1 6 rfl
  have hr4089 : R.eq 9 4 = false → R.eq 9 16 = false → R.eq 9 15 = false → R.eq 4 16 = false → R.eq 4 15 = false → R.eq 16 15 = false → False := hr4_of hnorain 4 3 1 6 0 rfl
  have hr4093 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 4 2 0 1 rfl
  have hr4106 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4110 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr4113 : R.eq 2 16 = false → R.eq 2 19 = false → R.eq 2 9 = false → R.eq 16 19 = false → R.eq 16 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 2 1 6 4 3 rfl
  have hr4115 : R.eq 5 2 = false → R.eq 5 16 = false → R.eq 5 19 = false → R.eq 2 16 = false → R.eq 2 19 = false → R.eq 16 19 = false → False := hr4_of hnorain 3 2 1 6 4 rfl
  have hr4119 : R.eq 5 1 = false → R.eq 5 0 = false → R.eq 5 16 = false → R.eq 1 0 = false → R.eq 1 16 = false → R.eq 0 16 = false → False := hr4_of hnorain 3 2 0 1 6 rfl
  have hr4120 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr4121 : R.eq 8 2 = false → R.eq 8 16 = false → R.eq 8 15 = false → R.eq 2 16 = false → R.eq 2 15 = false → R.eq 16 15 = false → False := hr4_of hnorain 4 2 1 6 0 rfl
  have hr4122 : R.eq 1 0 = false → R.eq 1 16 = false → R.eq 1 20 = false → R.eq 0 16 = false → R.eq 0 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 2 0 1 6 5 rfl
  have hr4124 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 5 3 0 1 rfl
  have hr4130 : R.eq 2 16 = false → R.eq 2 19 = false → R.eq 2 6 = false → R.eq 16 19 = false → R.eq 16 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 2 1 6 4 0 rfl
  have hr4134 : R.eq 11 16 = false → R.eq 11 19 = false → R.eq 11 8 = false → R.eq 16 19 = false → R.eq 16 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 1 6 4 2 rfl
  have hr4136 : R.eq 6 0 = false → R.eq 6 16 = false → R.eq 6 17 = false → R.eq 0 16 = false → R.eq 0 17 = false → R.eq 16 17 = false → False := hr4_of hnorain 4 0 1 6 2 rfl
  have hr4012 : R.eq 9 4 = false → R.eq 9 16 = false → R.eq 9 20 = false → R.eq 4 16 = false → R.eq 4 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 4 3 1 6 5 rfl
  have hr4033 : R.eq 16 18 = false → R.eq 16 5 = false → R.eq 16 1 = false → R.eq 18 5 = false → R.eq 18 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 1 6 3 2 0 rfl
  have hr4009 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 16 = false → R.eq 9 4 = false → R.eq 9 16 = false → R.eq 4 16 = false → False := hr4_of hnorain 5 4 3 1 6 rfl
  have hr4000 : R.eq 9 4 = false → R.eq 9 16 = false → R.eq 9 17 = false → R.eq 4 16 = false → R.eq 4 17 = false → R.eq 16 17 = false → False := hr4_of hnorain 4 3 1 6 2 rfl
  have hr3992 : R.eq 0 16 = false → R.eq 0 19 = false → R.eq 0 9 = false → R.eq 16 19 = false → R.eq 16 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 0 1 6 4 3 rfl
  have hr3991 : R.eq 9 3 = false → R.eq 9 0 = false → R.eq 9 16 = false → R.eq 3 0 = false → R.eq 3 16 = false → R.eq 0 16 = false → False := hr4_of hnorain 4 3 0 1 6 rfl
  have hr4102 : R.eq 0 16 = false → R.eq 0 20 = false → R.eq 0 13 = false → R.eq 16 20 = false → R.eq 16 13 = false → R.eq 20 13 = false → False := hr4_of hnorain 0 1 6 5 3 rfl
  have c4140 : R.eq 5 11 = false → R.eq 11 18 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4061; let u2 := hm4063; hr4010 u0 a1 (R.symmF a0) u2 (R.symmF a2) (R.symmF u1)
  have c4144 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm3999; let u2 := hm4125; hr4026 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4149 : R.eq 9 16 = false → R.eq 14 16 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4049; let u2 := hm4131; hr4040 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4152 : R.eq 2 20 = false → R.eq 8 16 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4038; let u2 := hm4131; hr4045 (R.symmF u0) a1 a2 u1 a0 u2
  have c4153 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4038; let u2 := hm4094; let u3 := hm4118; let u4 := hm4131; let u5 := R.symm 16 13 (r4_4 hr4133 u1 a1 a0 u4 (R.symmF u3)); let u6 := r4_1 hr4036 (R.symmF u2) a2 u1 a1 u4; R.transC u6 (R.symm 13 16 u5) u0
  have c4156 : R.eq 5 16 = false → R.eq 9 16 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4074; let u2 := hm4098; hr4053 u0 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c4159 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4021; let u2 := hm4057; hr4058 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4162 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4049; let u1 := hm4074; let u2 := hm4094; hr4064 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4170 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4038; let u2 := hm4131; hr4076 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4175 : R.eq 0 19 = false → R.eq 3 16 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4080; let u2 := hm4135; hr4084 (R.symmF u1) a1 a2 u2 a0 u0
  have c4176 : R.eq 2 14 = false → R.eq 8 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4038; let u2 := hm4057; hr4085 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c4180 : R.eq 4 15 = false → R.eq 9 15 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4019; let u2 := hm4035; hr4089 (R.symmF u2) a2 a1 u0 a0 (R.symmF u1)
  have c4182 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4057; let u2 := hm4079; hr4093 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4190 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4052; let u1 := hm4079; let u2 := hm4107; hr4106 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4192 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4079; let u2 := hm4100; hr4110 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4193 : R.eq 8 16 = false → R.eq 14 16 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4131; let u2 := of_f (fun u_h => c4152 u_h a0 a2); let u3 := of_f (fun u_h => c4176 u_h a0 a1); R.transC (R.symm 2 14 u3) u2 u0
  have c4194 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4039; let u2 := hm4098; hr4113 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c4196 : R.eq 2 19 = false → R.eq 5 16 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4039; let u2 := hm4094; hr4115 (R.symmF u2) a1 a2 u0 a0 u1
  have c4198 : R.eq 0 5 = false → R.eq 1 16 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm4079; let u1 := hm4117; let u2 := hm4135; hr4119 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4199 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4049; let u1 := hm4062; let u2 := hm4080; hr4120 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4200 : R.eq 2 15 = false → R.eq 8 15 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4028; let u2 := hm4038; hr4121 (R.symmF u1) a2 a1 u2 a0 (R.symmF u0)
  have c4201 : R.eq 0 20 = false → R.eq 1 16 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4079; let u1 := hm4131; let u2 := hm4135; hr4122 (R.symmF u0) a1 a2 u2 a0 u1
  have c4203 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4080; let u1 := hm4101; let u2 := hm4118; hr4124 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4208 : R.eq 2 6 = false → R.eq 6 16 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4039; let u2 := hm4090; hr4130 u0 a2 a0 u1 (R.symmF a1) (R.symmF u2)
  have c4210 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4118; let u2 := hm4131; hr4133 u0 a1 a0 u2 (R.symmF a2) (R.symmF u1)
  have c4211 : R.eq 8 11 = false → R.eq 11 19 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4039; let u2 := hm4100; hr4134 u0 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u2)
  have c4212 : R.eq 0 17 = false → R.eq 6 16 = false → R.eq 6 17 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4125; let u2 := hm4135; hr4136 (R.symmF u1) a1 a2 u2 a0 u0
  have c4213 : R.eq 18 20 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4002; let u1 := hm4014; let u2 := hm4021; let u3 := hm4024; let u4 := hm4035; let u5 := hm4037; let u6 := hm4038; let u7 := hm4049; let u8 := hm4061; let u9 := hm4074; let u10 := hm4094; let u11 := hm4098; let u12 := hm4100; let u13 := hm4131; let u14 := hm4135; let u15 := R.transF1 (R.symm 19 20 a1) u12; let u16 := R.transF1 (R.symm 19 20 a1) u11; let u17 := R.transF1 (R.symm 18 20 a0) u5; let u18 := R.transF1 (R.symm 18 20 a0) u3; let u19 := R.transF1 (R.symm 18 20 a0) u8; let u20 := r4_1 hr4012 (R.symmF u4) u16 u1 u18 u13; let u21 := R.transF1 (R.symm 9 16 u20) (R.symmF u7); let u22 := R.transF1 (R.symm 9 16 u20) u9; let u23 := of_f (fun u_h => c4193 u_h u21 u15); let u24 := r4_4 hr4036 (R.symmF u10) u22 u19 u6 u13; let u25 := R.transF1 (R.symm 8 16 u23) u2; let u26 := of_f (fun u_h => c4198 u_h u25 u22); let u27 := R.transF2 (R.symm 0 5 u26) (R.symmF u10); let u28 := R.transF2 (R.symm 0 5 u26) u0; let u29 := R.transF1 (R.symm 2 20 u24) u27; c4203 u28 u29 u17
  have c4214 : R.eq 14 16 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm3994; let u1 := hm4057; let u2 := hm4074; let u3 := hm4079; let u4 := hm4090; let u5 := hm4094; let u6 := hm4098; let u7 := hm4100; let u8 := hm4117; let u9 := hm4125; let u10 := hm4131; let u11 := hm4135; let u12 := R.transF1 (R.symm 14 16 a0) u1; let u13 := R.transF1 (R.symm 19 20 a1) u6; let u14 := R.transF1 (R.symm 19 20 a1) u7; let u15 := of_f (fun u_h => c4152 u_h u12 u14); let u16 := R.transF2 (R.symm 2 20 u15) (R.symmF u0); let u17 := R.transF1 a0 u11; let u18 := R.transF1 (R.symm 19 20 a1) u4; let u19 := R.transF2 (R.symm 2 20 u15) (R.symmF u13); let u20 := of_f (fun u_h => c4162 u19 u16 u_h); let u21 := of_f (fun u_h => c4144 u17 u_h u18); let u22 := R.transF1 (R.symm 0 20 u21) (R.symmF u3); let u23 := of_f (fun u_h => c4159 u_h u22 u14); R.transC u23 (R.symm 5 14 u20) u8
  have c4215 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4021; let u1 := hm4037; let u2 := hm4049; let u3 := hm4061; let u4 := hm4063; let u5 := hm4074; let u6 := hm4079; let u7 := hm4098; let u8 := hm4100; let u9 := hm4117; let u10 := hm4131; let u11 := hm4135; let u12 := of_t (fun u_h => c4214 u_h a0); let u13 := of_t (fun u_h => c4213 u_h a0); let u14 := R.transF1 (R.symm 19 20 a0) u7; let u15 := of_f (fun u_h => c4149 u_h u12 u14); let u16 := R.transF1 (R.symm 9 16 u15) u5; let u17 := R.transF1 (R.symm 19 20 a0) u8; let u18 := of_f (fun u_h => c4193 u_h u12 u17); let u19 := R.transF1 (R.symm 8 16 u18) u0; let u20 := R.symm 18 1 (r4_4 hr4033 u4 (R.symmF u16) (R.symmF u19) (R.symmF u3) (R.symmF u9)); let u21 := R.transF2 (R.symm 1 18 u20) (R.symmF u1); let u22 := R.transF2 (R.symm 1 18 u20) u13; let u23 := of_f (fun u_h => c4159 u_h u22 u17); let u24 := of_f (fun u_h => c4201 u_h u19 u22); let u25 := R.transF2 (R.symm 0 20 u24) (R.symmF u14); let u26 := R.transF1 (R.symm 1 14 u23) u6; let u27 := R.transF1 (R.symm 1 14 u23) (R.symmF u21); c4199 u25 u26 u27
  have c4216 : R.eq 5 20 = true → R.eq 1 3 = false → R.eq 3 5 = false → R.eq 8 20 = false → R.eq 9 20 = false → False := fun a0 a1 _ a3 a4 => let u0 := hm4021; let u1 := hm4049; let u2 := hm4057; let u3 := hm4062; let u4 := hm4094; let u5 := hm4117; let u6 := hm4131; let u7 := hm4135; let u8 := of_t (fun u_h => c4215 u_h); let u9 := R.transF1 (R.symm 5 20 a0) u5; let u10 := R.transF1 (R.symm 5 20 a0) u4; let u11 := of_f (fun u_h => c4152 u10 u_h a3); let u12 := R.transF1 u11 u7; let u13 := R.transF1 (R.symm 8 16 u11) u0; let u14 := R.transF1 (R.symm 8 16 u11) (R.symmF u2); let u15 := of_f (fun u_h => c4201 u_h u13 u9); let u16 := of_f (fun u_h => c4149 u_h u14 a4); let u17 := R.transF2 (R.symm 0 20 u15) (R.symmF u8); let u18 := R.transF1 (R.symm 9 16 u16) u3; let u19 := of_f (fun u_h => c4175 u17 u18 u_h); let u20 := of_f (fun u_h => c4192 u12 u17 u_h); R.transC u20 (R.symm 3 19 u19) a1
  have c4217 : R.eq 8 20 = false → R.eq 9 16 = true → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4021; let u2 := hm4037; let u3 := hm4038; let u4 := hm4061; let u5 := hm4063; let u6 := hm4074; let u7 := hm4080; let u8 := hm4094; let u9 := hm4117; let u10 := hm4131; let u11 := hm4135; let u12 := R.transF1 (R.symm 9 16 a1) u6; let u13 := of_f (fun u_h => c4193 u_h a2 a0); let u14 := R.transF2 (R.symm 9 16 a1) u10; let u15 := R.transF1 (R.symm 8 16 u13) u1; let u16 := of_f (fun u_h => c4198 u_h u15 u12); let u17 := R.symm 18 1 (r4_4 hr4033 u5 (R.symmF u12) (R.symmF u15) (R.symmF u4) (R.symmF u9)); let u18 := R.transF1 (R.symm 0 5 u16) (R.symmF u7); let u19 := R.transF2 (R.symm 0 5 u16) (R.symmF u8); let u20 := R.transF2 (R.symm 0 5 u16) u0; let u21 := R.transF2 (R.symm 1 18 u17) (R.symmF u2); let u22 := of_t (fun u_h => c4216 u_h u21 u18 a0 u14); let u23 := r4_4 hr4036 (R.symmF u8) u12 u22 u3 u10; let u24 := R.transF1 (R.symm 2 20 u23) u19; let u25 := of_f (fun u_h => c4203 u20 u24 u_h); let u26 := of_f (fun u_h => c4201 u24 u15 u_h); R.transC u26 (R.symm 3 20 u25) u21
  have c4218 : R.eq 9 16 = true → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4021; let u1 := hm4028; let u2 := hm4037; let u3 := hm4038; let u4 := hm4042; let u5 := hm4061; let u6 := hm4062; let u7 := hm4063; let u8 := hm4074; let u9 := hm4081; let u10 := hm4094; let u11 := hm4107; let u12 := hm4131; let u13 := hm4135; let u14 := of_t (fun u_h => c4215 u_h); let u15 := R.transF1 (R.symm 9 16 a0) u6; let u16 := R.transF1 (R.symm 9 16 a0) u8; let u17 := of_f (fun u_h => c4217 u_h a0 a1); let u18 := R.transF1 (R.symm 8 20 u17) u0; let u19 := R.transF1 (R.symm 8 20 u17) u1; let u20 := r4_2 hr4036 (R.symmF u10) u16 u3 u19 u12; let u21 := R.transF2 (R.symm 5 20 u20) (R.symmF u14); let u22 := R.transF2 (R.symm 8 20 u17) (R.symmF u12); let u23 := R.transF2 (R.symm 8 20 u17) (R.symmF u4); let u24 := R.transF2 (R.symm 5 20 u20) (R.symmF u4); let u25 := of_f (fun u_h => c4196 u_h u16 u21); let u26 := of_f (fun u_h => c4211 u23 u_h u22); let u27 := of_f (fun u_h => c4140 u24 u_h u16); let u28 := R.transF1 (R.symm 2 19 u25) (R.symmF u9); let u29 := R.trans 18 11 19 (R.symm 11 18 u27) u26; let u30 := R.transF1 (R.symm 18 19 u29) u2; let u31 := of_f (fun u_h => c4175 u_h u15 u30); let u32 := R.transF2 (R.symm 0 19 u31) u14; let u33 := of_f (fun u_h => c4190 u_h u32 u18); R.transC (R.symm 0 12 u33) u31 u28
  have c4219 : R.eq 2 20 = false → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4014; let u1 := hm4035; let u2 := hm4049; let u3 := hm4074; let u4 := hm4091; let u5 := hm4094; let u6 := hm4118; let u7 := hm4131; let u8 := of_t (fun u_h => c4218 u_h a1); let u9 := of_f (fun u_h => c4149 u8 a1 u_h); let u10 := R.symm 14 4 (r4_1 hr4009 (R.symmF u2) a1 (R.symmF u1) u8 u0); let u11 := R.transF1 (R.symm 4 14 u10) (R.symmF u4); let u12 := of_f (fun u_h => c4170 u_h a0 a1); let u13 := R.transF1 (R.symm 9 20 u9) u3; let u14 := of_f (fun u_h => c4153 u_h a0 u13); R.transC (R.symm 2 13 u14) u12 u11
  have c4220 : R.eq 9 16 = false → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm3994; let u1 := hm4004; let u2 := hm4014; let u3 := hm4015; let u4 := hm4018; let u5 := hm4028; let u6 := hm4035; let u7 := hm4049; let u8 := hm4062; let u9 := hm4079; let u10 := hm4091; let u11 := hm4131; let u12 := hm4135; let u13 := of_f (fun u_h => c4149 a0 a1 u_h); let u14 := R.symm 14 4 (r4_1 hr4009 (R.symmF u7) a1 (R.symmF u6) a0 u2); let u15 := of_f (fun u_h => c4219 u_h a1); let u16 := R.transF1 (R.symm 9 20 u13) u8; let u17 := R.trans 2 20 9 u15 (R.symm 9 20 u13); let u18 := R.transF1 (R.symm 4 14 u14) (R.symmF u10); let u19 := R.transF2 (R.symm 2 20 u15) (R.symmF u0); let u20 := R.transF1 (R.symm 2 20 u15) (R.symmF u5); let u21 := R.transF2 u17 u3; let u22 := of_f (fun u_h => c4176 u19 u_h a1); let u23 := r4_4 hr4000 (R.symmF u6) a0 u21 u2 u4; let u24 := R.transF1 u22 u12; let u25 := R.transF1 u23 u1; let u26 := R.transF1 (R.symm 4 14 u14) u25; let u27 := of_f (fun u_h => c4159 u26 u_h u20); let u28 := of_f (fun u_h => c4182 u24 u_h u26); let u29 := R.transF1 (R.symm 1 20 u27) u9; let u30 := R.transF2 (R.symm 0 14 u28) (R.symmF u18); c4203 u30 u29 u16
  have c4221 : R.eq 14 16 = false → False := fun a0 => let u0 := of_f (fun u_h => c4220 u_h a0); c4218 u0 a0
  have c4233 : R.eq 2 20 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4014; let u2 := hm4015; let u3 := hm4018; let u4 := hm4035; let u5 := hm4039; let u6 := hm4049; let u7 := hm4062; let u8 := hm4080; let u9 := hm4091; let u10 := hm4098; let u11 := hm4101; let u12 := hm4118; let u13 := hm4125; let u14 := hm4131; let u15 := hm4135; let u16 := of_t (fun u_h => c4215 u_h); let u17 := of_f (fun u_h => c4221 u_h); let u18 := R.transF1 (R.symm 14 16 u17) u0; let u19 := R.transF1 (R.symm 14 16 u17) u6; let u20 := R.transF2 (R.symm 2 20 a0) (R.symmF u16); let u21 := of_f (fun u_h => c4208 u_h u18 u20); let u22 := of_f (fun u_h => c4194 u_h u20 u19); let u23 := R.transF1 u21 u13; let u24 := R.transF2 u21 u2; let u25 := R.transF1 (R.symm 2 9 u22) u23; let u26 := r4_1 hr3992 u15 u25 u5 (R.symmF u19) (R.symmF u10); let u27 := R.transF2 (R.symm 0 19 u26) u16; let u28 := R.transF2 u22 u2; let u29 := of_f (fun u_h => c4212 u_h u18 u24); let u30 := r4_4 hr3991 (R.symmF u7) (R.symmF u25) u19 (R.symmF u8) u15; let u31 := r4_4 hr4000 (R.symmF u4) u19 u28 u1 u3; let u32 := R.transF1 (R.symm 3 16 u30) (R.symmF u11); let u33 := r4_2 hr4102 u15 u27 u14 (R.symmF u32) (R.symmF u12); let u34 := R.trans 0 17 4 u29 (R.symm 4 17 u31); R.transC (R.symm 0 4 u34) u33 u9
  have c4244 : R.eq 0 20 = false → R.eq 13 16 = false → False := fun a0 a1 => let u0 := hm4021; let u1 := hm4057; let u2 := hm4081; let u3 := hm4107; let u4 := hm4118; let u5 := hm4131; let u6 := hm4135; let u7 := of_f (fun u_h => c4221 u_h); let u8 := R.transF1 (R.symm 14 16 u7) u1; let u9 := of_t (fun u_h => c4233 u_h); let u10 := of_f (fun u_h => c4152 u9 u8 u_h); let u11 := R.transF1 (R.symm 8 20 u10) u0; let u12 := of_f (fun u_h => c4210 u_h u9 a1); let u13 := of_f (fun u_h => c4190 u_h a0 u11); let u14 := r4_2 hr4102 u6 a0 u5 (R.symmF a1) (R.symmF u4); let u15 := R.transF1 (R.symm 2 13 u12) (R.symmF u2); R.transC (R.symm 0 12 u13) u14 u15
  have c4245 : R.eq 13 16 = false → False := fun a0 => let u0 := hm4039; let u1 := hm4049; let u2 := hm4057; let u3 := hm4091; let u4 := hm4098; let u5 := hm4111; let u6 := hm4131; let u7 := hm4135; let u8 := of_t (fun u_h => c4215 u_h); let u9 := of_f (fun u_h => c4221 u_h); let u10 := R.transF1 (R.symm 14 16 u9) u2; let u11 := R.transF1 (R.symm 14 16 u9) u1; let u12 := of_t (fun u_h => c4233 u_h); let u13 := of_f (fun u_h => c4152 u12 u10 u_h); let u14 := of_f (fun u_h => c4244 u_h a0); let u15 := of_f (fun u_h => c4210 u_h u12 a0); let u16 := R.transF1 (R.symm 0 20 u14) (R.symmF u5); let u17 := R.transF2 (R.symm 0 20 u14) (R.symmF u8); let u18 := R.transF2 (R.symm 2 13 u15) (R.symmF u3); let u19 := R.transF2 (R.symm 8 20 u13) (R.symmF u16); let u20 := r4_2 hr3992 u7 u17 u0 (R.symmF u11) (R.symmF u4); let u21 := of_f (fun u_h => c4200 u_h u19 u10); let u22 := R.transF2 u20 u5; let u23 := R.transF1 (R.symm 2 15 u21) (R.symmF u18); c4180 u23 u22 u11
  exact let u0 := hm4002; let u1 := hm4038; let u2 := hm4049; let u3 := hm4074; let u4 := hm4094; let u5 := hm4098; let u6 := hm4118; let u7 := of_t (fun u_h => c4215 u_h); let u8 := of_f (fun u_h => c4221 u_h); let u9 := R.transF1 (R.symm 14 16 u8) u2; let u10 := of_t (fun u_h => c4233 u_h); let u11 := of_f (fun u_h => c4245 u_h); let u12 := R.transF1 u11 u1; let u13 := R.transF1 (R.symm 13 16 u11) u0; let u14 := of_f (fun u_h => c4153 u12 u10 u_h); let u15 := of_f (fun u_h => c4156 u13 u9 u_h); R.transC (R.symm 5 19 u15) u14 u7

theorem bad24_9 : ¬ PathGood 2 4 (codeToTourney 7 33028) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 33028 c
  have hm4014 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4024 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4066 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm3994 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4032 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm4087 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4010 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4046 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4116 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm3999 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4059 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4080 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm4021 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4064 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4031 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4060 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4008 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4143 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4030 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4037 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4077 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4078 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4100 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4149 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4011 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4120 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4015 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4148 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4086 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm4009 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4034 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4063 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4000 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4115 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4132 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4134 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4005 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4099 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4052 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4101 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4002 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4124 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4019 : R.eq 15 19 = false → R.eq 15 7 = false → R.eq 15 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 0 6 4 1 2 rfl
  have hr4038 : R.eq 11 2 = false → R.eq 11 8 = false → R.eq 11 6 = false → R.eq 2 8 = false → R.eq 2 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 5 1 2 4 0 rfl
  have hr4045 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 4 3 1 2 rfl
  have hr4055 : R.eq 15 20 = false → R.eq 15 14 = false → R.eq 15 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 0 6 5 4 3 rfl
  have hr4056 : R.eq 2 8 = false → R.eq 2 9 = false → R.eq 2 3 = false → R.eq 8 9 = false → R.eq 8 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 1 2 4 3 0 rfl
  have hr4057 : R.eq 20 12 = false → R.eq 20 8 = false → R.eq 20 9 = false → R.eq 12 8 = false → R.eq 12 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 6 5 2 4 3 rfl
  have hr4072 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4088 : R.eq 7 0 = false → R.eq 7 15 = false → R.eq 7 20 = false → R.eq 0 15 = false → R.eq 0 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 4 1 0 6 5 rfl
  have hr4092 : R.eq 6 15 = false → R.eq 6 18 = false → R.eq 6 4 = false → R.eq 15 18 = false → R.eq 15 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 4 0 6 3 1 rfl
  have hr4108 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4118 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4121 : R.eq 8 9 = false → R.eq 8 3 = false → R.eq 8 15 = false → R.eq 9 3 = false → R.eq 9 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 2 4 3 0 6 rfl
  have hr4127 : R.eq 8 9 = false → R.eq 8 4 = false → R.eq 8 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 4 3 1 0 rfl
  have hr4131 : R.eq 9 5 = false → R.eq 9 1 = false → R.eq 9 15 = false → R.eq 5 1 = false → R.eq 5 15 = false → R.eq 1 15 = false → False := hr4_of hnorain 4 3 2 0 6 rfl
  have hr4140 : R.eq 9 3 = false → R.eq 9 15 = false → R.eq 9 20 = false → R.eq 3 15 = false → R.eq 3 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 4 3 0 6 5 rfl
  have hr4142 : R.eq 3 15 = false → R.eq 3 19 = false → R.eq 3 7 = false → R.eq 15 19 = false → R.eq 15 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 3 0 6 4 1 rfl
  have hr4153 : R.eq 10 15 = false → R.eq 10 19 = false → R.eq 10 7 = false → R.eq 15 19 = false → R.eq 15 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 0 6 4 1 rfl
  have hr4157 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr4163 : R.eq 10 15 = false → R.eq 10 19 = false → R.eq 10 9 = false → R.eq 15 19 = false → R.eq 15 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 0 6 4 3 rfl
  have hr4166 : R.eq 15 18 = false → R.eq 15 5 = false → R.eq 15 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 0 6 3 2 4 rfl
  have hr4007 : R.eq 9 4 = false → R.eq 9 2 = false → R.eq 9 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 4 3 1 2 0 rfl
  have hr4016 : R.eq 5 8 = false → R.eq 5 6 = false → R.eq 5 15 = false → R.eq 8 6 = false → R.eq 8 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 3 2 4 0 6 rfl
  have c4177 : R.eq 2 15 = false → R.eq 7 15 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4024; let u2 := hm4066; hr4019 u1 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u2)
  have c4186 : R.eq 2 6 = false → R.eq 6 11 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4032; let u2 := hm4087; hr4038 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u2)
  have c4193 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4046; let u2 := hm4116; hr4045 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4198 : R.eq 9 15 = false → R.eq 14 15 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4059; let u2 := hm4080; hr4055 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4199 : R.eq 2 3 = false → R.eq 3 8 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4032; let u2 := hm4064; hr4056 u1 a2 a0 u0 (R.symmF a1) (R.symmF u2)
  have c4200 : R.eq 8 20 = false → R.eq 9 12 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4031; let u2 := hm4060; hr4057 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4210 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4046; let u2 := hm4059; hr4072 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4220 : R.eq 0 20 = false → R.eq 7 15 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4080; let u2 := hm4143; hr4088 (R.symmF u0) a1 a2 u2 a0 u1
  have c4223 : R.eq 4 6 = false → R.eq 6 18 = false → R.eq 4 15 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4037; let u2 := hm4077; hr4092 u2 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u0)
  have c4236 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4059; let u2 := hm4078; hr4108 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4244 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4100; let u2 := hm4149; hr4118 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4246 : R.eq 3 8 = false → R.eq 8 15 = false → R.eq 9 15 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4021; let u2 := hm4064; hr4121 u1 (R.symmF a0) a1 (R.symmF u2) a2 u0
  have c4251 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4046; let u2 := hm4120; hr4127 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4255 : R.eq 1 9 = false → R.eq 5 15 = false → R.eq 9 15 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4078; let u2 := hm4148; hr4131 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4262 : R.eq 3 20 = false → R.eq 9 15 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4064; let u2 := hm4080; hr4140 (R.symmF u1) a1 a2 u0 a0 u2
  have c4264 : R.eq 3 7 = false → R.eq 3 19 = false → R.eq 7 15 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4014; let u2 := hm4024; hr4142 u0 a1 a0 u2 (R.symmF a2) (R.symmF u1)
  have c4272 : R.eq 7 10 = false → R.eq 10 19 = false → R.eq 7 15 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4024; let u2 := hm4086; hr4153 u2 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u0)
  have c4276 : R.eq 5 20 = false → R.eq 8 13 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4034; let u2 := hm4149; hr4157 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4282 : R.eq 9 10 = false → R.eq 10 19 = false → R.eq 9 15 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4086; let u2 := hm4116; hr4163 u1 a1 (R.symmF a0) u0 (R.symmF a2) (R.symmF u2)
  have c4285 : R.eq 5 15 = false → R.eq 8 15 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4037; let u2 := hm4063; hr4166 u1 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u0
  have c4292 : R.eq 14 15 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4010; let u2 := hm4014; let u3 := hm4015; let u4 := hm4032; let u5 := hm4046; let u6 := hm4059; let u7 := hm4060; let u8 := hm4066; let u9 := hm4115; let u10 := hm4116; let u11 := hm4120; let u12 := hm4132; let u13 := hm4134; let u14 := hm4143; let u15 := R.transF1 (R.symm 14 15 a0) u13; let u16 := R.transF1 (R.symm 19 20 a1) u10; let u17 := R.transF1 a0 u3; let u18 := R.transF1 (R.symm 14 15 a0) u6; let u19 := R.transF1 a1 u0; let u20 := R.transF1 (R.symm 19 20 a1) u2; let u21 := of_f (fun u_h => c4282 u_h u19 u18); let u22 := of_f (fun u_h => c4272 u_h u19 u15); let u23 := of_f (fun u_h => c4220 u_h u15 u20); let u24 := R.transF1 (R.symm 7 10 u22) u8; let u25 := R.trans 0 20 19 u23 (R.symm 19 20 a1); let u26 := R.transF1 (R.symm 0 20 u23) (R.symmF u11); let u27 := R.transF1 u21 u24; let u28 := R.transF1 (R.symm 0 19 u25) (R.symmF u11); let u29 := of_f (fun u_h => c4210 u_h u26 u16); let u30 := of_f (fun u_h => c4193 u27 u_h u28); let u31 := R.transF1 u29 u17; let u32 := R.trans 2 19 20 u30 a1; let u33 := R.symm 9 1 (r4_2 hr4007 (R.symmF u5) (R.symmF u27) (R.symmF u1) (R.symmF u31) (R.symmF u9)); let u34 := R.transF1 (R.symm 2 20 u32) (R.symmF u4); let u35 := R.transF2 u33 u12; c4200 u34 u35 u16
  have c4293 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4005; let u1 := hm4021; let u2 := hm4034; let u3 := hm4059; let u4 := hm4077; let u5 := hm4078; let u6 := hm4080; let u7 := hm4087; let u8 := hm4099; let u9 := hm4116; let u10 := of_t (fun u_h => c4292 u_h a0); let u11 := R.transF1 (R.symm 19 20 a0) u8; let u12 := R.transF1 (R.symm 19 20 a0) u9; let u13 := of_f (fun u_h => c4198 u_h u10 u12); let u14 := R.transF1 (R.symm 9 15 u13) u5; let u15 := R.transF1 (R.symm 9 15 u13) u1; let u16 := r4_1 hr4016 u2 u14 (R.symmF u7) u15 u4; let u17 := R.transF2 (R.symm 5 6 u16) u0; let u18 := R.transF2 (R.symm 5 6 u16) u11; c4236 u17 u18 u12
  have c4294 : R.eq 9 15 = true → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4005; let u1 := hm4010; let u2 := hm4021; let u3 := hm4030; let u4 := hm4034; let u5 := hm4046; let u6 := hm4052; let u7 := hm4063; let u8 := hm4077; let u9 := hm4078; let u10 := hm4087; let u11 := hm4101; let u12 := hm4143; let u13 := R.transF1 a0 u12; let u14 := R.transF1 (R.symm 9 15 a0) u5; let u15 := R.transF1 (R.symm 9 15 a0) u9; let u16 := R.transF1 (R.symm 9 15 a0) u2; let u17 := r4_1 hr4016 u4 u15 (R.symmF u10) u16 u8; let u18 := of_f (fun u_h => c4285 u15 u16 u_h); let u19 := R.transF2 (R.symm 5 6 u17) u0; let u20 := R.transF2 u17 u7; let u21 := R.transF1 u18 u3; let u22 := of_f (fun u_h => c4236 u19 u_h a1); let u23 := of_f (fun u_h => c4223 u_h u20 u14); let u24 := of_f (fun u_h => c4251 u_h u13 u21); let u25 := R.trans 6 5 20 (R.symm 5 6 u17) u22; let u26 := R.transF1 (R.symm 4 6 u23) u1; let u27 := R.transF2 u24 u11; let u28 := R.transF2 (R.symm 6 20 u25) (R.symmF u6); c4186 u26 u28 u27
  have c4295 : R.eq 9 15 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4002; let u1 := hm4034; let u2 := hm4059; let u3 := hm4064; let u4 := hm4066; let u5 := hm4080; let u6 := hm4115; let u7 := hm4134; let u8 := hm4148; let u9 := of_t (fun u_h => c4293 u_h); let u10 := of_f (fun u_h => c4198 a0 u_h a1); let u11 := of_f (fun u_h => c4262 u_h a0 a1); let u12 := R.transF1 (R.symm 14 15 u10) u7; let u13 := R.transF2 (R.symm 3 20 u11) (R.symmF u9); let u14 := of_f (fun u_h => c4264 u_h u13 u12); let u15 := R.transF1 u14 u4; let u16 := R.transF2 (R.symm 3 7 u14) u0; let u17 := of_f (fun u_h => c4199 u15 u16 u_h); let u18 := of_f (fun u_h => c4246 u16 u_h a0); let u19 := R.transF1 (R.symm 2 9 u17) u6; let u20 := R.transF1 (R.symm 8 15 u18) u1; c4255 u19 u20 a0
  have c4296 : R.eq 9 20 = false → False := fun a0 => let u0 := of_t (fun u_h => c4294 u_h a0); c4295 u0 a0
  exact let u0 := hm4002; let u1 := hm4021; let u2 := hm4024; let u3 := hm4032; let u4 := hm4046; let u5 := hm4066; let u6 := hm4078; let u7 := hm4080; let u8 := hm4124; let u9 := hm4149; let u10 := of_t (fun u_h => c4293 u_h); let u11 := of_f (fun u_h => c4296 u_h); let u12 := R.transF2 (R.symm 9 20 u11) (R.symmF u7); let u13 := R.transF1 (R.symm 9 20 u11) u4; let u14 := R.transF1 (R.symm 9 20 u11) u1; let u15 := R.transF1 (R.symm 9 20 u11) u6; let u16 := of_f (fun u_h => c4276 u15 u_h u14); let u17 := R.transF1 u16 u8; let u18 := R.transF1 (R.symm 8 13 u16) u3; let u19 := of_f (fun u_h => c4246 u17 u_h u12); let u20 := of_f (fun u_h => c4244 u18 u_h u13); let u21 := R.transF1 (R.symm 8 15 u19) u3; let u22 := R.transF1 (R.symm 8 15 u19) u0; let u23 := R.transF2 (R.symm 2 20 u20) (R.symmF u10); c4177 u21 u22 u23

theorem bad24_10 : ¬ PathGood 2 4 (codeToTourney 7 35072) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 35072 c
  have hm4008 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm4041 : R.eq 15 16 = false := hm2_of hnomono 0 6 1 rfl
  have hm4152 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm3999 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4037 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4036 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4050 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4079 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4039 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4102 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4159 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4028 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4177 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4109 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4113 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4016 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4104 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm4186 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4010 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4030 : R.eq 10 11 = false := R.symmF (hm2_of hnomono 1 5 0 rfl)
  have hm4182 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4019 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4053 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4077 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4111 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm4005 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4178 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4048 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4115 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4195 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4001 : R.eq 15 17 = false := hm2_of hnomono 0 6 2 rfl
  have hm4013 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4100 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4117 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm4144 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4176 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4006 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4027 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4082 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4120 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4136 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4194 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4055 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4062 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4084 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4021 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4085 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4166 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4040 : R.eq 15 16 = false → R.eq 15 11 = false → R.eq 15 14 = false → R.eq 16 11 = false → R.eq 16 14 = false → R.eq 11 14 = false → False := hr4_of hnorain 0 6 1 5 4 rfl
  have hr4074 : R.eq 17 2 = false → R.eq 17 11 = false → R.eq 17 14 = false → R.eq 2 11 = false → R.eq 2 14 = false → R.eq 11 14 = false → False := hr4_of hnorain 6 2 1 5 4 rfl
  have hr4076 : R.eq 20 12 = false → R.eq 20 8 = false → R.eq 20 9 = false → R.eq 12 8 = false → R.eq 12 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 6 5 2 4 3 rfl
  have hr4086 : R.eq 15 19 = false → R.eq 15 9 = false → R.eq 15 5 = false → R.eq 19 9 = false → R.eq 19 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 0 6 4 3 2 rfl
  have hr4096 : R.eq 12 1 = false → R.eq 12 15 = false → R.eq 12 19 = false → R.eq 1 15 = false → R.eq 1 19 = false → R.eq 15 19 = false → False := hr4_of hnorain 5 2 0 6 4 rfl
  have hr4112 : R.eq 11 12 = false → R.eq 11 8 = false → R.eq 11 6 = false → R.eq 12 8 = false → R.eq 12 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 1 5 2 4 0 rfl
  have hr4122 : R.eq 7 0 = false → R.eq 7 15 = false → R.eq 7 20 = false → R.eq 0 15 = false → R.eq 0 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 4 1 0 6 5 rfl
  have hr4123 : R.eq 15 20 = false → R.eq 15 12 = false → R.eq 15 8 = false → R.eq 20 12 = false → R.eq 20 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 0 6 5 2 4 rfl
  have hr4126 : R.eq 8 7 = false → R.eq 8 11 = false → R.eq 8 10 = false → R.eq 7 11 = false → R.eq 7 10 = false → R.eq 11 10 = false → False := hr4_of hnorain 2 4 1 5 0 rfl
  have hr4140 : R.eq 13 5 = false → R.eq 13 8 = false → R.eq 13 7 = false → R.eq 5 8 = false → R.eq 5 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 5 3 2 4 1 rfl
  have hr4150 : R.eq 11 14 = false → R.eq 11 9 = false → R.eq 11 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 1 5 4 3 2 rfl
  have hr4158 : R.eq 7 11 = false → R.eq 7 10 = false → R.eq 7 15 = false → R.eq 11 10 = false → R.eq 11 15 = false → R.eq 10 15 = false → False := hr4_of hnorain 4 1 5 0 6 rfl
  have hr4187 : R.eq 15 20 = false → R.eq 15 14 = false → R.eq 15 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 0 6 5 4 1 rfl
  have hr4188 : R.eq 16 11 = false → R.eq 16 12 = false → R.eq 16 8 = false → R.eq 11 12 = false → R.eq 11 8 = false → R.eq 12 8 = false → False := hr4_of hnorain 6 1 5 2 4 rfl
  have hr4192 : R.eq 18 4 = false → R.eq 18 11 = false → R.eq 18 12 = false → R.eq 4 11 = false → R.eq 4 12 = false → R.eq 11 12 = false → False := hr4_of hnorain 6 3 1 5 2 rfl
  have hr4202 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr4207 : R.eq 13 5 = false → R.eq 13 8 = false → R.eq 13 6 = false → R.eq 5 8 = false → R.eq 5 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 5 3 2 4 0 rfl
  have hr3992 : R.eq 11 10 = false → R.eq 11 15 = false → R.eq 11 19 = false → R.eq 10 15 = false → R.eq 10 19 = false → R.eq 15 19 = false → False := hr4_of hnorain 1 5 0 6 4 rfl
  have hr4043 : R.eq 15 20 = false → R.eq 15 12 = false → R.eq 15 2 = false → R.eq 20 12 = false → R.eq 20 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 0 6 5 2 1 rfl
  have hr4063 : R.eq 8 6 = false → R.eq 8 15 = false → R.eq 8 20 = false → R.eq 6 15 = false → R.eq 6 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 2 4 0 6 5 rfl
  have hr3997 : R.eq 11 13 = false → R.eq 11 3 = false → R.eq 11 15 = false → R.eq 13 3 = false → R.eq 13 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 1 5 3 0 6 rfl
  have c4224 : R.eq 11 15 = false → R.eq 14 15 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4041; let u2 := hm4152; hr4040 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4243 : R.eq 2 14 = false → R.eq 11 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4037; let u2 := hm4152; hr4074 (R.symmF u1) (R.symmF a1) (R.symmF a2) u0 a0 u2
  have c4245 : R.eq 8 20 = false → R.eq 9 12 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4050; let u2 := hm4079; hr4076 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4250 : R.eq 5 15 = false → R.eq 9 15 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4102; let u2 := hm4159; hr4086 u0 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c4260 : R.eq 1 19 = false → R.eq 12 15 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4039; let u2 := hm4177; hr4096 (R.symmF u2) a1 a2 u0 a0 u1
  have c4269 : R.eq 6 11 = false → R.eq 6 12 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4109; let u2 := hm4113; hr4112 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4275 : R.eq 0 20 = false → R.eq 7 15 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4104; let u2 := hm4186; hr4122 (R.symmF u0) a1 a2 u2 a0 u1
  have c4276 : R.eq 8 15 = false → R.eq 12 15 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4079; let u2 := hm4104; hr4123 u2 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c4279 : R.eq 7 10 = false → R.eq 8 10 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4030; let u2 := hm4182; hr4126 (R.symmF u0) a2 a1 u2 a0 (R.symmF u1)
  have c4291 : R.eq 5 7 = false → R.eq 7 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4019; let u2 := hm4053; hr4140 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u0)
  have c4300 : R.eq 5 11 = false → R.eq 9 11 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4077; let u1 := hm4102; let u2 := hm4152; hr4150 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4307 : R.eq 7 10 = false → R.eq 7 15 = false → R.eq 11 15 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4111; let u2 := hm4182; hr4158 u2 a0 a1 (R.symmF u0) a2 u1
  have c4328 : R.eq 7 15 = false → R.eq 14 15 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4104; let u2 := hm4178; hr4187 u1 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u2)
  have c4329 : R.eq 8 11 = false → R.eq 8 16 = false → R.eq 12 16 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4050; let u2 := hm4109; hr4188 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u1)
  have c4333 : R.eq 4 12 = false → R.eq 11 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4048; let u1 := hm4109; let u2 := hm4115; hr4192 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4341 : R.eq 5 20 = false → R.eq 8 13 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4053; let u2 := hm4195; hr4202 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4346 : R.eq 5 6 = false → R.eq 6 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4053; let u2 := hm4113; hr4207 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u2)
  have c4357 : R.eq 8 11 = true → False := fun a0 => let u0 := hm4001; let u1 := hm4005; let u2 := hm4010; let u3 := hm4013; let u4 := hm4036; let u5 := hm4053; let u6 := hm4100; let u7 := hm4117; let u8 := hm4144; let u9 := hm4152; let u10 := hm4176; let u11 := hm4178; let u12 := R.transF2 (R.symm 8 11 a0) u10; let u13 := R.transF1 (R.symm 8 11 a0) (R.symmF u4); let u14 := R.transF2 a0 u7; let u15 := R.transF1 (R.symm 8 11 a0) u5; let u16 := of_f (fun u_h => c4300 u15 u13 u_h); let u17 := R.transF2 (R.symm 5 14 u16) (R.symmF u3); let u18 := R.transF1 (R.symm 5 14 u16) u8; let u19 := R.transF2 (R.symm 5 14 u16) u1; let u20 := R.transF2 (R.symm 5 14 u16) (R.symmF u11); let u21 := of_f (fun u_h => c4346 u17 u_h u12); let u22 := of_f (fun u_h => c4243 u18 u14 u_h); let u23 := of_f (fun u_h => c4341 u19 u12 u_h); let u24 := of_f (fun u_h => c4291 u20 u_h u12); let u25 := R.transF2 u21 u6; let u26 := R.transF2 (R.symm 14 17 u22) (R.symmF u0); let u27 := R.transF1 (R.symm 8 20 u23) u2; let u28 := of_f (fun u_h => c4328 u_h u26 u27); R.transC (R.symm 7 13 u24) u28 u25
  have c4358 : R.eq 7 10 = true → False := fun a0 => let u0 := hm4006; let u1 := hm4027; let u2 := hm4030; let u3 := hm4039; let u4 := hm4077; let u5 := hm4079; let u6 := hm4082; let u7 := hm4100; let u8 := hm4102; let u9 := hm4104; let u10 := hm4109; let u11 := hm4111; let u12 := hm4113; let u13 := hm4120; let u14 := hm4136; let u15 := hm4144; let u16 := hm4152; let u17 := hm4159; let u18 := hm4177; let u19 := hm4186; let u20 := hm4194; let u21 := of_t (fun u_h => c4357 u_h); let u22 := R.transF2 (R.symm 7 10 a0) u0; let u23 := R.transF2 a0 u1; let u24 := R.transF2 (R.symm 7 10 a0) u11; let u25 := of_f (fun u_h => c4328 u24 u_h u22); let u26 := of_f (fun u_h => c4275 u_h u24 u22); let u27 := R.transF1 (R.symm 14 15 u25) u16; let u28 := r4_2 hr3992 (R.symmF u2) u27 u11 u23 u3; let u29 := R.transF1 u28 u14; let u30 := of_f (fun u_h => c4269 u29 u_h u21); let u31 := R.transF2 u30 u7; let u32 := R.transF1 (R.symm 14 15 u25) u4; let u33 := R.transF1 (R.symm 0 20 u26) (R.symmF u6); let u34 := R.transF1 (R.symm 11 19 u28) (R.symmF u10); let u35 := R.symm 15 2 (r4_2 hr4043 u9 (R.symmF u31) (R.symmF u5) (R.symmF u33) (R.symmF u13)); let u36 := of_f (fun u_h => c4260 u_h u31 u34); let u37 := R.transF1 (R.symm 2 15 u35) (R.symmF u15); let u38 := of_f (fun u_h => c4250 u37 u32 u_h); R.transC u36 (R.symm 5 19 u38) u20
  have c4447 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4006; let u1 := hm4041; let u2 := hm4053; let u3 := hm4055; let u4 := hm4062; let u5 := hm4079; let u6 := hm4084; let u7 := hm4100; let u8 := hm4104; let u9 := hm4109; let u10 := hm4111; let u11 := hm4113; let u12 := hm4152; let u13 := hm4178; let u14 := hm4182; let u15 := of_t (fun u_h => c4357 u_h); let u16 := of_t (fun u_h => c4358 u_h); let u17 := of_f (fun u_h => c4279 u16 u_h u15); let u18 := R.transF2 (R.symm 8 10 u17) u0; let u19 := R.transF2 (R.symm 8 10 u17) u10; let u20 := of_f (fun u_h => c4276 u19 u_h u18); let u21 := r4_4 hr4063 (R.symmF u11) u19 u18 u7 u8; let u22 := R.transF1 u20 u7; let u23 := R.transF1 (R.symm 12 15 u20) u9; let u24 := R.transF2 (R.symm 12 15 u20) u1; let u25 := R.transF2 (R.symm 12 15 u20) u3; let u26 := of_f (fun u_h => c4269 u_h u22 u15); let u27 := of_f (fun u_h => c4307 u16 u_h u23); let u28 := of_f (fun u_h => c4329 u15 u_h u24); let u29 := R.trans 11 6 20 (R.symm 6 11 u26) u21; let u30 := R.transF1 (R.symm 7 15 u27) (R.symmF u13); let u31 := R.transF1 (R.symm 8 16 u28) u2; let u32 := of_f (fun u_h => c4224 u23 u30 u_h); let u33 := R.transF1 u32 u31; let u34 := of_f (fun u_h => c4245 u18 u_h a0); let u35 := R.transF1 u29 a0; let u36 := R.transF1 (R.symm 9 12 u34) u4; let u37 := of_f (fun u_h => c4300 u_h u35 u33); let u38 := of_f (fun u_h => c4333 u36 u_h u25); R.transC u37 u38 u6
  exact let u0 := hm4006; let u1 := hm4019; let u2 := hm4021; let u3 := hm4030; let u4 := hm4039; let u5 := hm4053; let u6 := hm4085; let u7 := hm4100; let u8 := hm4102; let u9 := hm4104; let u10 := hm4109; let u11 := hm4111; let u12 := hm4113; let u13 := hm4136; let u14 := hm4159; let u15 := hm4166; let u16 := hm4176; let u17 := hm4182; let u18 := of_t (fun u_h => c4357 u_h); let u19 := of_t (fun u_h => c4358 u_h); let u20 := of_f (fun u_h => c4279 u19 u_h u18); let u21 := R.transF2 (R.symm 8 10 u20) u0; let u22 := R.transF2 (R.symm 8 10 u20) u11; let u23 := R.transF1 (R.symm 8 10 u20) u5; let u24 := of_f (fun u_h => c4276 u22 u_h u21); let u25 := r4_4 hr4063 (R.symmF u12) u22 u21 u7 u9; let u26 := R.transF1 u24 u7; let u27 := R.transF1 (R.symm 12 15 u24) u10; let u28 := of_f (fun u_h => c4269 u_h u26 u18); let u29 := R.trans 11 6 20 (R.symm 6 11 u28) u25; let u30 := R.transF2 u28 u13; let u31 := r4_4 hr3992 (R.symmF u3) u27 u30 u11 u4; let u32 := R.transF1 (R.symm 10 19 u31) u23; let u33 := of_f (fun u_h => c4447 u_h); let u34 := R.transF1 (R.symm 9 20 u33) u6; let u35 := R.transF2 (R.symm 9 20 u33) (R.symmF u9); let u36 := R.transF1 u29 u34; let u37 := of_f (fun u_h => c4250 u_h u35 u32); let u38 := r4_4 hr3997 u16 (R.symmF u36) u27 (R.symmF u15) u2; R.transC u37 (R.symm 13 15 u38) u1

theorem bad24_11 : ¬ PathGood 2 4 (codeToTourney 7 65793) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 65793 c
  have hm4000 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4066 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4148 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4022 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4023 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4049 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4003 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4140 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4053 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4105 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4065 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4038 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4068 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4075 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4115 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4094 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4124 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4095 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4008 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4040 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4133 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4052 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4088 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4110 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4013 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4096 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm4098 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4010 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4024 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4027 : R.eq 16 17 = false := hm2_of hnomono 1 6 2 rfl
  have hm4132 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4153 : R.eq 0 16 = false := hm2_of hnomono 0 1 6 rfl
  have hm4034 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4051 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4074 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4076 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4126 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4106 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4093 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4118 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4007 : R.eq 8 7 = false → R.eq 8 16 = false → R.eq 8 20 = false → R.eq 7 16 = false → R.eq 7 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 2 4 1 6 5 rfl
  have hr4030 : R.eq 8 9 = false → R.eq 8 4 = false → R.eq 8 16 = false → R.eq 9 4 = false → R.eq 9 16 = false → R.eq 4 16 = false → False := hr4_of hnorain 2 4 3 1 6 rfl
  have hr4036 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 5 4 0 1 rfl
  have hr4045 : R.eq 4 16 = false → R.eq 4 19 = false → R.eq 4 6 = false → R.eq 16 19 = false → R.eq 16 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 3 1 6 4 0 rfl
  have hr4054 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 1 6 5 4 3 rfl
  have hr4063 : R.eq 20 12 = false → R.eq 20 8 = false → R.eq 20 9 = false → R.eq 12 8 = false → R.eq 12 9 = false → R.eq 8 9 = false → False := hr4_of hnorain 6 5 2 4 3 rfl
  have hr4080 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 3 = false → R.eq 8 9 = false → R.eq 8 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 5 2 4 3 0 rfl
  have hr4081 : R.eq 16 19 = false → R.eq 16 9 = false → R.eq 16 3 = false → R.eq 19 9 = false → R.eq 19 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 1 6 4 3 0 rfl
  have hr4083 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4104 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 5 2 4 3 1 rfl
  have hr4122 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4123 : R.eq 8 9 = false → R.eq 8 3 = false → R.eq 8 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 2 4 3 0 1 rfl
  have hr4137 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr4150 : R.eq 9 5 = false → R.eq 9 2 = false → R.eq 9 16 = false → R.eq 5 2 = false → R.eq 5 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 4 3 2 1 6 rfl
  have hr4004 : R.eq 9 4 = false → R.eq 9 16 = false → R.eq 9 17 = false → R.eq 4 16 = false → R.eq 4 17 = false → R.eq 16 17 = false → False := hr4_of hnorain 4 3 1 6 2 rfl
  have hr4085 : R.eq 9 5 = false → R.eq 9 1 = false → R.eq 9 0 = false → R.eq 5 1 = false → R.eq 5 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 3 2 0 1 rfl
  have hr4006 : R.eq 16 18 = false → R.eq 16 5 = false → R.eq 16 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 1 6 3 2 4 rfl
  have hr3995 : R.eq 17 8 = false → R.eq 17 9 = false → R.eq 17 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 2 4 3 1 rfl
  have hr4037 : R.eq 14 7 = false → R.eq 14 16 = false → R.eq 14 18 = false → R.eq 7 16 = false → R.eq 7 18 = false → R.eq 16 18 = false → False := hr4_of hnorain 5 4 1 6 3 rfl
  have hr4012 : R.eq 12 8 = false → R.eq 12 6 = false → R.eq 12 0 = false → R.eq 8 6 = false → R.eq 8 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 5 2 4 0 1 rfl
  have c4156 : R.eq 7 20 = false → R.eq 8 16 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4066; let u2 := hm4148; hr4007 (R.symmF u0) a1 a2 u1 a0 u2
  have c4161 : R.eq 4 8 = false → R.eq 8 16 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4023; let u2 := hm4049; hr4030 u1 (R.symmF a0) a1 (R.symmF u2) a2 u0
  have c4166 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4003; let u2 := hm4140; hr4036 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4171 : R.eq 4 6 = false → R.eq 6 16 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4053; let u2 := hm4105; hr4045 u0 a2 a0 u1 (R.symmF a1) (R.symmF u2)
  have c4173 : R.eq 9 16 = false → R.eq 14 16 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4065; let u2 := hm4148; hr4054 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4178 : R.eq 8 20 = false → R.eq 9 12 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4038; let u2 := hm4068; hr4063 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4188 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4038; let u2 := hm4075; hr4080 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c4189 : R.eq 3 16 = false → R.eq 3 19 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4075; let u2 := hm4115; hr4081 u0 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u1)
  have c4191 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4049; let u2 := hm4065; hr4083 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4203 : R.eq 4 8 = false → R.eq 4 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4038; let u2 := hm4049; hr4104 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c4215 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4068; let u1 := hm4094; let u2 := hm4124; hr4122 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4216 : R.eq 0 8 = false → R.eq 0 9 = false → R.eq 3 8 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4075; let u2 := hm4095; hr4123 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4225 : R.eq 5 20 = false → R.eq 8 13 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4040; let u2 := hm4133; hr4137 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4236 : R.eq 2 9 = false → R.eq 5 16 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4052; let u1 := hm4088; let u2 := hm4110; hr4150 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4241 : R.eq 17 20 = true → R.eq 6 16 = false → R.eq 19 20 = true → False := fun a0 _ a2 => let u0 := hm4013; let u1 := hm4023; let u2 := hm4040; let u3 := hm4066; let u4 := hm4068; let u5 := hm4096; let u6 := hm4098; let u7 := hm4115; let u8 := hm4148; let u9 := R.transF1 (R.symm 17 20 a0) u5; let u10 := R.transF1 (R.symm 19 20 a2) u7; let u11 := of_f (fun u_h => c4178 u9 u_h u10); let u12 := R.transF1 u11 u6; let u13 := R.transF1 (R.symm 19 20 a2) u0; let u14 := of_f (fun u_h => c4156 u13 u_h u9); let u15 := R.transF1 (R.symm 8 16 u14) u2; let u16 := R.transF1 (R.symm 8 16 u14) (R.symmF u1); c4236 u12 u15 u16
  have c4242 : R.eq 14 16 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4003; let u1 := hm4010; let u2 := hm4022; let u3 := hm4024; let u4 := hm4027; let u5 := hm4049; let u6 := hm4065; let u7 := hm4088; let u8 := hm4094; let u9 := hm4105; let u10 := hm4115; let u11 := hm4132; let u12 := hm4140; let u13 := hm4153; let u14 := R.transF1 (R.symm 14 16 a0) u0; let u15 := R.transF1 a0 u2; let u16 := R.transF1 (R.symm 14 16 a0) u6; let u17 := R.transF1 (R.symm 19 20 a1) u10; let u18 := of_f (fun u_h => c4191 u15 u_h u17); let u19 := R.transF1 a0 u13; let u20 := R.transF1 (R.symm 19 20 a1) u9; let u21 := of_t (fun u_h => c4241 u_h u14 a1); let u22 := R.transF2 (R.symm 4 20 u18) (R.symmF u21); let u23 := of_f (fun u_h => c4166 u19 u_h u20); let u24 := r4_2 hr4004 (R.symmF u5) u16 u2 u22 u4; let u25 := R.transF2 (R.symm 0 20 u23) (R.symmF u17); let u26 := R.transF1 u24 u1; let u27 := R.transF1 u24 u3; let u28 := of_f (fun u_h => c4236 u27 u_h u16); let u29 := R.symm 5 0 (r4_4 hr4085 (R.symmF u7) (R.symmF u26) (R.symmF u25) (R.symmF u11) (R.symmF u8)); R.transC u29 u28 u13
  have c4243 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4010; let u2 := hm4023; let u3 := hm4027; let u4 := hm4034; let u5 := hm4040; let u6 := hm4049; let u7 := hm4051; let u8 := hm4065; let u9 := hm4066; let u10 := hm4068; let u11 := hm4074; let u12 := hm4076; let u13 := hm4088; let u14 := hm4096; let u15 := hm4115; let u16 := hm4124; let u17 := hm4126; let u18 := hm4148; let u19 := hm4153; let u20 := of_t (fun u_h => c4242 u_h a0); let u21 := R.transF1 (R.symm 19 20 a0) u15; let u22 := of_f (fun u_h => c4173 u_h u20 u21); let u23 := R.transF1 u22 u19; let u24 := R.transF1 (R.symm 9 16 u22) u13; let u25 := R.transF1 (R.symm 9 16 u22) u2; let u26 := R.transF2 (R.symm 9 16 u22) u3; let u27 := R.symm 18 8 (r4_4 hr4006 u12 (R.symmF u24) (R.symmF u25) (R.symmF u11) u5); let u28 := R.transF1 u27 u7; let u29 := R.transF1 u27 u4; let u30 := R.transF1 (R.symm 8 18 u27) u0; let u31 := of_f (fun u_h => c4216 u_h u23 u28); let u32 := R.symm 17 4 (r4_2 hr3995 (R.symmF u14) (R.symmF u26) u2 (R.symmF u29) (R.symmF u6)); let u33 := r4_2 hr4037 (R.symmF u17) u20 u9 u30 u12; let u34 := R.transF1 u33 u4; let u35 := of_f (fun u_h => c4191 u34 u_h u21); let u36 := R.transF2 (R.symm 4 20 u35) (R.symmF u10); let u37 := R.trans 17 4 20 (R.symm 4 17 u32) u35; let u38 := of_f (fun u_h => c4203 u29 u36 u_h); let u39 := R.transF1 (R.symm 17 20 u37) u1; let u40 := R.transF1 (R.symm 17 20 u37) u14; let u41 := R.transF1 (R.symm 9 12 u38) u23; let u42 := of_f (fun u_h => c4215 u41 u_h u39); R.transC (R.symm 0 8 u31) u42 u40
  have c4244 : R.eq 9 20 = false → R.eq 8 16 = false → R.eq 14 16 = false → R.eq 17 20 = false → False := fun a0 a1 a2 a3 => let u0 := hm4000; let u1 := hm4023; let u2 := hm4027; let u3 := hm4034; let u4 := hm4040; let u5 := hm4049; let u6 := hm4065; let u7 := hm4066; let u8 := hm4074; let u9 := hm4076; let u10 := hm4088; let u11 := hm4096; let u12 := hm4126; let u13 := hm4148; let u14 := of_f (fun u_h => c4173 u_h a2 a0); let u15 := R.transF1 (R.symm 9 16 u14) u10; let u16 := R.symm 18 8 (r4_4 hr4006 u9 (R.symmF u15) (R.symmF a1) (R.symmF u8) u4); let u17 := R.transF2 (R.symm 9 16 u14) u2; let u18 := R.transF1 u16 u3; let u19 := R.transF1 (R.symm 8 18 u16) u0; let u20 := R.symm 17 4 (r4_2 hr3995 (R.symmF u11) (R.symmF u17) u1 (R.symmF u18) (R.symmF u5)); let u21 := r4_2 hr4037 (R.symmF u12) a2 u7 u19 u9; let u22 := R.transF2 (R.symm 4 17 u20) a3; let u23 := of_f (fun u_h => c4191 u_h u22 a0); R.transC u23 u21 u3
  have c4245 : R.eq 8 16 = false → R.eq 14 16 = false → R.eq 17 20 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4049; let u2 := hm4088; let u3 := hm4106; let u4 := hm4148; let u5 := of_f (fun u_h => c4244 u_h a0 a1 a2); let u6 := R.transF1 (R.symm 9 20 u5) u0; let u7 := R.transF1 (R.symm 9 20 u5) u2; let u8 := of_f (fun u_h => c4225 u7 u_h u6); let u9 := R.transF1 u8 u3; let u10 := of_f (fun u_h => c4161 u9 a0 u_h); R.transC (R.symm 9 16 u10) u5 u4
  have c4246 : R.eq 8 16 = true → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4023; let u1 := hm4038; let u2 := hm4065; let u3 := hm4068; let u4 := hm4088; let u5 := hm4093; let u6 := hm4095; let u7 := hm4105; let u8 := hm4115; let u9 := hm4118; let u10 := hm4140; let u11 := hm4148; let u12 := hm4153; let u13 := R.transF1 a0 u12; let u14 := R.transF2 (R.symm 8 16 a0) u11; let u15 := R.transF1 (R.symm 8 16 a0) (R.symmF u0); let u16 := of_f (fun u_h => c4173 u15 a1 u_h); let u17 := R.transF2 (R.symm 9 20 u16) (R.symmF u3); let u18 := R.transF1 (R.symm 9 20 u16) u4; let u19 := of_f (fun u_h => c4225 u18 u_h u14); let u20 := R.transF1 u19 u9; let u21 := of_f (fun u_h => c4188 u20 u_h u17); let u22 := R.transF1 (R.symm 8 16 a0) u20; let u23 := R.transF1 (R.symm 3 12 u21) u6; let u24 := of_f (fun u_h => c4189 u22 u_h u15); let u25 := R.symm 12 6 (r4_1 hr4012 (R.symmF u1) (R.symmF u23) (R.symmF u5) (R.symmF u13) (R.symmF u10)); let u26 := R.transF2 (R.symm 3 19 u24) (R.symmF u7); R.transC u21 (R.symm 6 12 u25) u26
  have c4247 : R.eq 9 20 = true → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4010; let u1 := hm4023; let u2 := hm4049; let u3 := hm4068; let u4 := hm4088; let u5 := hm4095; let u6 := hm4106; let u7 := hm4118; let u8 := hm4124; let u9 := hm4153; let u10 := R.transF2 (R.symm 9 20 a0) (R.symmF u3); let u11 := R.transF1 (R.symm 9 20 a0) u1; let u12 := R.transF1 (R.symm 9 20 a0) u4; let u13 := of_t (fun u_h => c4246 u_h a1); let u14 := of_f (fun u_h => c4225 u12 u_h u11); let u15 := of_f (fun u_h => c4245 u13 a1 u_h); let u16 := R.transF1 u14 u7; let u17 := R.transF1 u14 u6; let u18 := R.transF1 (R.symm 17 20 u15) u0; let u19 := of_f (fun u_h => c4188 u16 u_h u10); let u20 := of_f (fun u_h => c4161 u17 u13 u_h); let u21 := R.transF1 (R.symm 3 12 u19) u5; let u22 := R.transF1 u20 u9; let u23 := of_f (fun u_h => c4215 u21 u_h u18); let u24 := of_f (fun u_h => c4216 u_h u22 u16); R.transC (R.symm 0 8 u24) u23 u11
  have c4248 : R.eq 8 16 = false → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4010; let u1 := hm4040; let u2 := hm4051; let u3 := hm4065; let u4 := hm4068; let u5 := hm4074; let u6 := hm4076; let u7 := hm4088; let u8 := hm4096; let u9 := hm4124; let u10 := hm4148; let u11 := hm4153; let u12 := of_t (fun u_h => c4247 u_h a1); let u13 := of_f (fun u_h => c4245 a0 a1 u_h); let u14 := of_f (fun u_h => c4173 u_h a1 u12); let u15 := R.transF1 (R.symm 17 20 u13) u0; let u16 := R.transF1 (R.symm 17 20 u13) u8; let u17 := R.transF1 u14 u11; let u18 := R.transF1 (R.symm 9 16 u14) u7; let u19 := of_f (fun u_h => c4178 u16 u_h u12); let u20 := R.symm 18 8 (r4_4 hr4006 u6 (R.symmF u18) (R.symmF a0) (R.symmF u5) u1); let u21 := R.transF1 (R.symm 9 12 u19) u17; let u22 := R.transF1 u20 u2; let u23 := of_f (fun u_h => c4215 u21 u_h u15); let u24 := of_f (fun u_h => c4216 u_h u17 u22); R.transC (R.symm 0 8 u24) u23 u16
  have c4249 : R.eq 14 16 = false → False := fun a0 => let u0 := of_t (fun u_h => c4246 u_h a0); c4248 u0 a0
  have c4260 : R.eq 4 20 = true → False := fun a0 => let u0 := hm4003; let u1 := hm4040; let u2 := hm4049; let u3 := hm4053; let u4 := hm4065; let u5 := hm4068; let u6 := hm4093; let u7 := hm4098; let u8 := hm4105; let u9 := of_t (fun u_h => c4243 u_h); let u10 := of_f (fun u_h => c4249 u_h); let u11 := R.transF1 (R.symm 14 16 u10) u0; let u12 := R.transF1 (R.symm 14 16 u10) u4; let u13 := R.transF2 (R.symm 4 20 a0) (R.symmF u9); let u14 := R.transF2 (R.symm 4 20 a0) (R.symmF u5); let u15 := of_f (fun u_h => c4171 u_h u11 u13); let u16 := R.transF2 (R.symm 4 6 u15) u6; let u17 := of_f (fun u_h => c4161 u16 u_h u12); let u18 := of_f (fun u_h => c4203 u16 u14 u_h); let u19 := R.transF1 (R.symm 8 16 u17) u1; let u20 := R.transF1 u18 u7; c4236 u20 u19 u12
  exact let u0 := hm4022; let u1 := hm4023; let u2 := hm4038; let u3 := hm4049; let u4 := hm4065; let u5 := hm4068; let u6 := hm4088; let u7 := hm4093; let u8 := hm4095; let u9 := hm4105; let u10 := hm4106; let u11 := hm4115; let u12 := hm4118; let u13 := hm4140; let u14 := hm4153; let u15 := of_f (fun u_h => c4249 u_h); let u16 := R.transF1 u15 u0; let u17 := R.transF1 (R.symm 14 16 u15) u4; let u18 := of_t (fun u_h => c4260 u_h); let u19 := of_f (fun u_h => c4191 u16 u18 u_h); let u20 := R.transF2 (R.symm 9 20 u19) (R.symmF u5); let u21 := R.transF1 (R.symm 9 20 u19) u1; let u22 := R.transF1 (R.symm 9 20 u19) u6; let u23 := of_f (fun u_h => c4225 u22 u_h u21); let u24 := R.transF1 u23 u12; let u25 := R.transF1 u23 u10; let u26 := of_f (fun u_h => c4188 u24 u_h u20); let u27 := of_f (fun u_h => c4161 u25 u_h u17); let u28 := R.transF1 (R.symm 3 12 u26) u8; let u29 := R.transF1 u27 u14; let u30 := R.transF1 (R.symm 8 16 u27) u24; let u31 := R.symm 12 6 (r4_1 hr4012 (R.symmF u2) (R.symmF u28) (R.symmF u7) (R.symmF u29) (R.symmF u13)); let u32 := of_f (fun u_h => c4189 u30 u_h u17); let u33 := R.trans 3 12 6 u26 (R.symm 6 12 u31); R.transC (R.symm 3 6 u33) u32 u9

theorem bad24_12 : ¬ PathGood 2 4 (codeToTourney 7 65794) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 65794 c
  have hm4018 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4019 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4049 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4000 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4037 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4066 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4054 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4111 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm3996 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4064 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4159 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm3998 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4036 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4002 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4030 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4052 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4075 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4150 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4070 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4086 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4118 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4128 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4007 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4147 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4068 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4100 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4053 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4004 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4137 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4009 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4028 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm4057 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4097 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4113 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4127 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4131 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4072 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4073 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4095 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4112 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4132 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4029 : R.eq 8 9 = false → R.eq 8 4 = false → R.eq 8 16 = false → R.eq 9 4 = false → R.eq 9 16 = false → R.eq 4 16 = false → False := hr4_of hnorain 2 4 3 1 6 rfl
  have hr4031 : R.eq 5 8 = false → R.eq 5 7 = false → R.eq 5 16 = false → R.eq 8 7 = false → R.eq 8 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 3 2 4 1 6 rfl
  have hr4046 : R.eq 4 16 = false → R.eq 4 19 = false → R.eq 4 6 = false → R.eq 16 19 = false → R.eq 16 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 3 1 6 4 0 rfl
  have hr4055 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 1 6 5 4 3 rfl
  have hr4079 : R.eq 11 16 = false → R.eq 11 19 = false → R.eq 11 6 = false → R.eq 16 19 = false → R.eq 16 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 5 1 6 4 0 rfl
  have hr4110 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 4 = false → R.eq 8 9 = false → R.eq 8 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 5 2 4 3 1 rfl
  have hr4119 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 5 4 0 2 rfl
  have hr4123 : R.eq 16 18 = false → R.eq 16 3 = false → R.eq 16 1 = false → R.eq 18 3 = false → R.eq 18 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 1 6 3 0 2 rfl
  have hr4126 : R.eq 9 5 = false → R.eq 9 2 = false → R.eq 9 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 4 3 2 1 0 rfl
  have hr4145 : R.eq 11 16 = false → R.eq 11 19 = false → R.eq 11 9 = false → R.eq 16 19 = false → R.eq 16 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 1 6 4 3 rfl
  have hr4152 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr4154 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr4161 : R.eq 9 5 = false → R.eq 9 2 = false → R.eq 9 16 = false → R.eq 5 2 = false → R.eq 5 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 4 3 2 1 6 rfl
  have hr4165 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 5 4 1 0 rfl
  have hr4016 : R.eq 9 4 = false → R.eq 9 16 = false → R.eq 9 20 = false → R.eq 4 16 = false → R.eq 4 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 4 3 1 6 5 rfl
  have hr4012 : R.eq 11 0 = false → R.eq 11 1 = false → R.eq 11 8 = false → R.eq 0 1 = false → R.eq 0 8 = false → R.eq 1 8 = false → False := hr4_of hnorain 5 1 0 2 4 rfl
  have hr4005 : R.eq 16 18 = false → R.eq 16 5 = false → R.eq 16 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 1 6 3 2 4 rfl
  have hr4032 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 1 = false → R.eq 13 3 = false → R.eq 13 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 6 5 3 0 2 rfl
  have c4175 : R.eq 4 8 = false → R.eq 8 16 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4019; let u2 := hm4049; hr4029 u1 (R.symmF a0) a1 (R.symmF u2) a2 u0
  have c4176 : R.eq 5 7 = false → R.eq 5 16 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4037; let u2 := hm4066; hr4031 u1 a0 a1 (R.symmF u0) a2 u2
  have c4185 : R.eq 4 6 = false → R.eq 6 16 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4054; let u2 := hm4111; hr4046 u0 a2 a0 u1 (R.symmF a1) (R.symmF u2)
  have c4188 : R.eq 9 16 = false → R.eq 14 16 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4064; let u2 := hm4159; hr4055 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4203 : R.eq 6 11 = false → R.eq 6 16 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4054; let u2 := hm4111; hr4079 u0 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u2)
  have c4228 : R.eq 4 8 = false → R.eq 4 12 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4036; let u2 := hm4049; hr4110 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 (R.symmF a0) (R.symmF u2)
  have c4233 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4002; let u2 := hm4030; hr4119 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4237 : R.eq 1 16 = false → R.eq 1 18 = false → R.eq 3 16 = false → False := fun a0 a1 a2 => let u0 := hm4052; let u1 := hm4075; let u2 := hm4150; hr4123 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4240 : R.eq 0 5 = false → R.eq 0 9 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm4070; let u1 := hm4086; let u2 := hm4118; hr4126 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4253 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4054; let u2 := hm4128; hr4145 u0 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u2)
  have c4258 : R.eq 5 20 = false → R.eq 8 13 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4037; let u2 := hm4147; hr4152 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4260 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4068; let u1 := hm4070; let u2 := hm4100; hr4154 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4266 : R.eq 2 9 = false → R.eq 5 16 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4086; let u2 := hm4118; hr4161 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4270 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4004; let u2 := hm4137; hr4165 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4273 : R.eq 14 16 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4002; let u1 := hm4009; let u2 := hm4018; let u3 := hm4019; let u4 := hm4028; let u5 := hm4030; let u6 := hm4036; let u7 := hm4049; let u8 := hm4057; let u9 := hm4064; let u10 := hm4097; let u11 := hm4111; let u12 := hm4113; let u13 := hm4127; let u14 := hm4128; let u15 := hm4131; let u16 := hm4159; let u17 := R.transF1 (R.symm 14 16 a0) u0; let u18 := R.transF1 (R.symm 19 20 a1) u14; let u19 := R.transF1 (R.symm 14 16 a0) u9; let u20 := r4_4 hr4016 (R.symmF u7) u19 u18 u2 u16; let u21 := R.transF1 (R.symm 19 20 a1) u11; let u22 := R.transF1 (R.symm 19 20 a1) u1; let u23 := R.transF1 a1 u8; let u24 := R.transF1 (R.symm 4 20 u20) u15; let u25 := of_f (fun u_h => c4270 u_h u24 u22); let u26 := of_f (fun u_h => c4253 u_h u23 u19); let u27 := of_f (fun u_h => c4203 u_h u17 u23); let u28 := R.transF1 (R.symm 0 14 u25) (R.symmF u10); let u29 := R.transF1 (R.symm 9 11 u26) u3; let u30 := R.transF1 (R.symm 6 11 u27) u5; let u31 := of_f (fun u_h => c4233 u28 u_h u21); let u32 := R.transF1 (R.symm 1 20 u31) (R.symmF u13); let u33 := of_f (fun u_h => c4260 u_h u24 u32); let u34 := r4_4 hr4012 (R.symmF u12) (R.symmF u30) (R.symmF u29) u10 u4; R.transC (R.symm 0 8 u34) u33 u6
  have c4274 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4004; let u1 := hm4019; let u2 := hm4028; let u3 := hm4037; let u4 := hm4053; let u5 := hm4064; let u6 := hm4066; let u7 := hm4072; let u8 := hm4073; let u9 := hm4075; let u10 := hm4086; let u11 := hm4097; let u12 := hm4128; let u13 := hm4150; let u14 := hm4159; let u15 := of_t (fun u_h => c4273 u_h a0); let u16 := R.transF1 (R.symm 19 20 a0) u12; let u17 := of_f (fun u_h => c4188 u_h u15 u16); let u18 := R.transF1 (R.symm 9 16 u17) u8; let u19 := R.transF1 u17 u4; let u20 := R.transF1 (R.symm 9 16 u17) u10; let u21 := R.transF1 (R.symm 9 16 u17) u1; let u22 := of_f (fun u_h => c4176 u_h u20 u21); let u23 := R.symm 18 8 (r4_4 hr4005 u9 (R.symmF u20) (R.symmF u21) (R.symmF u7) u3); let u24 := R.transF1 u22 u0; let u25 := R.transF1 (R.symm 8 18 u23) u2; let u26 := of_f (fun u_h => c4240 u24 u_h u19); let u27 := of_f (fun u_h => c4237 u_h u25 u18); let u28 := R.trans 0 9 16 u26 u17; R.transC u28 (R.symm 1 16 u27) u11
  have c4275 : R.eq 9 16 = true → False := fun a0 => let u0 := hm4004; let u1 := hm4019; let u2 := hm4028; let u3 := hm4037; let u4 := hm4053; let u5 := hm4066; let u6 := hm4072; let u7 := hm4073; let u8 := hm4075; let u9 := hm4086; let u10 := hm4097; let u11 := hm4150; let u12 := R.transF1 (R.symm 9 16 a0) u7; let u13 := R.transF1 a0 u4; let u14 := R.transF1 (R.symm 9 16 a0) u9; let u15 := R.transF1 (R.symm 9 16 a0) u1; let u16 := of_f (fun u_h => c4176 u_h u14 u15); let u17 := R.symm 18 8 (r4_4 hr4005 u8 (R.symmF u14) (R.symmF u15) (R.symmF u6) u3); let u18 := R.transF1 u16 u0; let u19 := R.transF1 (R.symm 8 18 u17) u2; let u20 := of_f (fun u_h => c4240 u18 u_h u13); let u21 := of_f (fun u_h => c4237 u_h u19 u12); let u22 := R.trans 0 9 16 u20 a0; R.transC u22 (R.symm 1 16 u21) u10
  have c4276 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4002; let u1 := hm4018; let u2 := hm4037; let u3 := hm4049; let u4 := hm4054; let u5 := hm4064; let u6 := hm4068; let u7 := hm4095; let u8 := hm4100; let u9 := hm4111; let u10 := hm4159; let u11 := of_t (fun u_h => c4274 u_h); let u12 := of_t (fun u_h => c4275 u_h); let u13 := of_f (fun u_h => c4188 u12 u_h a0); let u14 := r4_4 hr4016 (R.symmF u3) u12 a0 u1 u10; let u15 := R.transF1 (R.symm 14 16 u13) u0; let u16 := R.transF2 (R.symm 4 20 u14) (R.symmF u11); let u17 := R.transF2 (R.symm 4 20 u14) (R.symmF u6); let u18 := of_f (fun u_h => c4185 u_h u15 u16); let u19 := R.transF2 (R.symm 4 6 u18) u7; let u20 := of_f (fun u_h => c4228 u19 u17 u_h); let u21 := of_f (fun u_h => c4175 u19 u_h u12); let u22 := R.transF1 u20 u8; let u23 := R.transF1 (R.symm 8 16 u21) u2; c4266 u22 u23 u12
  exact let u0 := hm4019; let u1 := hm4028; let u2 := hm4068; let u3 := hm4073; let u4 := hm4086; let u5 := hm4097; let u6 := hm4112; let u7 := hm4127; let u8 := hm4131; let u9 := hm4132; let u10 := hm4147; let u11 := hm4150; let u12 := of_f (fun u_h => c4276 u_h); let u13 := R.transF1 (R.symm 9 20 u12) u3; let u14 := R.transF2 (R.symm 9 20 u12) (R.symmF u2); let u15 := R.transF1 (R.symm 9 20 u12) u0; let u16 := R.transF1 (R.symm 9 20 u12) u4; let u17 := of_f (fun u_h => c4258 u16 u_h u15); let u18 := R.transF1 (R.symm 8 13 u17) u1; let u19 := R.transF1 u17 u6; let u20 := R.symm 20 1 (r4_2 hr4032 (R.symmF u10) (R.symmF u13) (R.symmF u9) (R.symmF u18) (R.symmF u11)); let u21 := of_f (fun u_h => c4228 u19 u_h u14); let u22 := R.transF1 (R.symm 1 20 u20) u5; let u23 := R.transF1 (R.symm 1 20 u20) (R.symmF u7); let u24 := R.transF1 (R.symm 4 12 u21) u8; c4260 u24 u22 u23

theorem bad24_13 : ¬ PathGood 2 4 (codeToTourney 7 66816) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 66816 c
  have hm4001 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4078 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4201 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4007 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4018 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4106 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm4017 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm4063 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4077 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4157 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4065 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4091 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4110 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm3999 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4067 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4134 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4020 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm4028 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm4107 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4168 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm4182 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4030 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4084 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4004 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4167 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4152 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4040 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm4135 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4014 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4052 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4183 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4049 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4066 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4124 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm4126 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4205 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm4016 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4026 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4036 : R.eq 16 17 = false := hm2_of hnomono 1 6 2 rfl
  have hm4070 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4136 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4140 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4027 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4089 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4090 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4122 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hr4011 : R.eq 8 7 = false → R.eq 8 16 = false → R.eq 8 20 = false → R.eq 7 16 = false → R.eq 7 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 2 4 1 6 5 rfl
  have hr4035 : R.eq 19 7 = false → R.eq 19 0 = false → R.eq 19 10 = false → R.eq 7 0 = false → R.eq 7 10 = false → R.eq 0 10 = false → False := hr4_of hnorain 6 4 1 0 5 rfl
  have hr4041 : R.eq 10 14 = false → R.eq 10 9 = false → R.eq 10 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 0 5 4 3 1 rfl
  have hr4068 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 1 6 5 4 3 rfl
  have hr4069 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr4088 : R.eq 16 18 = false → R.eq 16 3 = false → R.eq 16 10 = false → R.eq 18 3 = false → R.eq 18 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 1 6 3 0 5 rfl
  have hr4094 : R.eq 11 16 = false → R.eq 11 19 = false → R.eq 11 6 = false → R.eq 16 19 = false → R.eq 16 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 5 1 6 4 0 rfl
  have hr4187 : R.eq 6 10 = false → R.eq 6 11 = false → R.eq 6 16 = false → R.eq 10 11 = false → R.eq 10 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 4 0 5 1 6 rfl
  have hr3991 : R.eq 10 11 = false → R.eq 10 16 = false → R.eq 10 19 = false → R.eq 11 16 = false → R.eq 11 19 = false → R.eq 16 19 = false → False := hr4_of hnorain 0 5 1 6 4 rfl
  have hr4101 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4115 : R.eq 9 5 = false → R.eq 9 1 = false → R.eq 9 10 = false → R.eq 5 1 = false → R.eq 5 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 4 3 2 0 5 rfl
  have hr4130 : R.eq 17 2 = false → R.eq 17 0 = false → R.eq 17 10 = false → R.eq 2 0 = false → R.eq 2 10 = false → R.eq 0 10 = false → False := hr4_of hnorain 6 2 1 0 5 rfl
  have hr4141 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 1 6 5 4 0 rfl
  have hr4151 : R.eq 10 14 = false → R.eq 10 7 = false → R.eq 10 16 = false → R.eq 14 7 = false → R.eq 14 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 0 5 4 1 6 rfl
  have hr4181 : R.eq 11 16 = false → R.eq 11 19 = false → R.eq 11 9 = false → R.eq 16 19 = false → R.eq 16 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 1 6 4 3 rfl
  have hr4188 : R.eq 6 10 = false → R.eq 6 13 = false → R.eq 6 4 = false → R.eq 10 13 = false → R.eq 10 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 0 5 3 1 rfl
  have hr4189 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr3992 : R.eq 10 12 = false → R.eq 10 2 = false → R.eq 10 16 = false → R.eq 12 2 = false → R.eq 12 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 0 5 2 1 6 rfl
  have hr4005 : R.eq 9 4 = false → R.eq 9 16 = false → R.eq 9 17 = false → R.eq 4 16 = false → R.eq 4 17 = false → R.eq 16 17 = false → False := hr4_of hnorain 4 3 1 6 2 rfl
  have hr4009 : R.eq 16 18 = false → R.eq 16 5 = false → R.eq 16 8 = false → R.eq 18 5 = false → R.eq 18 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 1 6 3 2 4 rfl
  have c4210 : R.eq 7 20 = false → R.eq 8 16 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4078; let u2 := hm4201; hr4011 (R.symmF u0) a1 a2 u1 a0 u2
  have c4216 : R.eq 0 19 = false → R.eq 7 10 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4018; let u2 := hm4106; hr4035 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4217 : R.eq 4 10 = false → R.eq 9 10 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4063; let u2 := hm4077; hr4041 u0 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c4232 : R.eq 9 16 = false → R.eq 14 16 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4077; let u2 := hm4201; hr4068 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4233 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4063; let u1 := hm4077; let u2 := hm4157; hr4069 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4245 : R.eq 3 16 = false → R.eq 10 16 = false → R.eq 10 18 = false → False := fun a0 a1 a2 => let u0 := hm4065; let u1 := hm4091; let u2 := hm4110; hr4088 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4248 : R.eq 6 11 = false → R.eq 6 16 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4067; let u2 := hm4134; hr4094 u0 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u2)
  have c4253 : R.eq 6 16 = false → R.eq 10 16 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4020; let u2 := hm4028; let u3 := hm4067; let u4 := hm4134; let u5 := r4_1 hr4187 u2 a0 u1 a1 u0; let u6 := R.transF2 u5 u4; hr3991 u1 a1 a2 u0 u6 u3
  have c4255 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4063; let u2 := hm4077; hr4101 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4265 : R.eq 1 9 = false → R.eq 5 10 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4107; let u1 := hm4168; let u2 := hm4182; hr4115 (R.symmF u0) (R.symmF a0) a2 (R.symmF u2) a1 u1
  have c4276 : R.eq 0 17 = false → R.eq 2 10 = false → R.eq 10 17 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4084; let u2 := hm4106; hr4130 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c4283 : R.eq 6 16 = false → R.eq 6 20 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4004; let u2 := hm4201; hr4141 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4293 : R.eq 7 10 = false → R.eq 10 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4078; let u2 := hm4167; hr4151 u0 (R.symmF a0) a1 (R.symmF u2) a2 u1
  have c4317 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4067; let u2 := hm4152; hr4181 u0 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u2)
  have c4321 : R.eq 6 11 = false → R.eq 6 16 = false → R.eq 10 16 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4020; let u2 := hm4028; hr4187 u2 a0 a1 u1 a2 u0
  have c4322 : R.eq 4 6 = false → R.eq 6 13 = false → R.eq 4 10 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4040; let u2 := hm4135; hr4188 u0 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u2)
  have c4323 : R.eq 5 20 = false → R.eq 8 13 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4052; let u2 := hm4183; hr4189 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4342 : R.eq 17 20 = true → R.eq 6 16 = false → R.eq 6 20 = false → R.eq 10 16 = false → R.eq 10 20 = true → False := fun a0 a1 _ a3 a4 => let u0 := hm4018; let u1 := hm4030; let u2 := hm4049; let u3 := hm4066; let u4 := hm4078; let u5 := hm4124; let u6 := hm4126; let u7 := hm4134; let u8 := hm4201; let u9 := hm4205; let u10 := of_f (fun u_h => c4253 a1 a3 u_h); let u11 := R.transF1 u10 u0; let u12 := R.trans 10 20 17 a4 (R.symm 17 20 a0); let u13 := R.transF1 (R.symm 17 20 a0) u5; let u14 := R.transF1 (R.symm 10 20 a4) u11; let u15 := of_f (fun u_h => c4210 u14 u_h u13); let u16 := R.transF1 u12 u1; let u17 := R.transF1 (R.symm 8 16 u15) (R.symmF u2); hr3992 u9 (R.symmF u16) a3 (R.symmF u6) u17 u3
  have c4343 : R.eq 14 16 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4016; let u2 := hm4017; let u3 := hm4026; let u4 := hm4036; let u5 := hm4063; let u6 := hm4070; let u7 := hm4077; let u8 := hm4134; let u9 := hm4136; let u10 := hm4140; let u11 := hm4152; let u12 := hm4157; let u13 := hm4168; let u14 := hm4182; let u15 := R.transF1 (R.symm 14 16 a0) u0; let u16 := R.transF1 (R.symm 14 16 a0) u2; let u17 := R.transF1 a0 u3; let u18 := R.transF1 (R.symm 14 16 a0) u7; let u19 := R.transF1 (R.symm 19 20 a1) u8; let u20 := of_f (fun u_h => c4253 u15 u16 u_h); let u21 := of_f (fun u_h => c4321 u_h u15 u16); let u22 := R.transF1 u20 u11; let u23 := R.transF2 u21 u8; let u24 := of_f (fun u_h => c4217 u_h u22 u17); let u25 := of_f (fun u_h => c4317 u_h u23 u18); let u26 := R.transF2 (R.symm 9 11 u25) u6; let u27 := of_f (fun u_h => c4255 u17 u_h u26); let u28 := R.trans 10 4 20 (R.symm 4 10 u24) u27; let u29 := R.transF2 (R.symm 14 16 a0) u4; let u30 := R.transF1 u25 u9; let u31 := of_t (fun u_h => c4342 u_h u15 u19 u16 u28); let u32 := of_f (fun u_h => c4233 u30 u_h u17); let u33 := R.transF2 (R.symm 4 20 u27) (R.symmF u31); let u34 := R.transF2 (R.symm 10 20 u28) (R.symmF u31); let u35 := R.transF2 (R.symm 0 14 u32) u29; let u36 := r4_2 hr4005 (R.symmF u5) u18 u3 u33 u4; let u37 := of_f (fun u_h => c4276 u35 u_h u34); let u38 := R.transF1 u36 u1; let u39 := R.transF1 (R.symm 2 10 u37) (R.symmF u10); c4265 u38 u39 u22
  have c4344 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4001; let u1 := hm4018; let u2 := hm4027; let u3 := hm4028; let u4 := hm4052; let u5 := hm4077; let u6 := hm4078; let u7 := hm4089; let u8 := hm4090; let u9 := hm4091; let u10 := hm4107; let u11 := hm4110; let u12 := hm4122; let u13 := hm4134; let u14 := hm4167; let u15 := hm4201; let u16 := of_t (fun u_h => c4343 u_h a0); let u17 := R.transF1 (R.symm 19 20 a0) u13; let u18 := of_f (fun u_h => c4283 u_h u17 u16); let u19 := R.transF1 (R.symm 6 16 u18) (R.symmF u3); let u20 := R.transF1 (R.symm 6 16 u18) (R.symmF u12); let u21 := of_f (fun u_h => c4293 u_h u19 u16); let u22 := R.transF2 u21 u1; let u23 := R.transF1 (R.symm 7 10 u21) (R.symmF u0); let u24 := R.transF1 (R.symm 19 20 a0) u22; let u25 := R.transF2 (R.symm 7 10 u21) u24; let u26 := of_f (fun u_h => c4210 u25 u20 u_h); let u27 := R.transF1 (R.symm 8 20 u26) (R.symmF u2); let u28 := of_f (fun u_h => c4232 u_h u16 u27); let u29 := R.transF1 (R.symm 9 16 u28) u7; let u30 := R.transF1 (R.symm 9 16 u28) u10; let u31 := of_f (fun u_h => c4245 u29 u19 u_h); let u32 := R.symm 18 8 (r4_4 hr4009 u9 (R.symmF u30) (R.symmF u20) (R.symmF u8) u4); R.transC u32 (R.symm 10 18 u31) u23
  have c4347 : R.eq 10 16 = true → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4028; let u1 := hm4067; let u2 := hm4070; let u3 := hm4078; let u4 := hm4106; let u5 := hm4134; let u6 := hm4136; let u7 := hm4201; let u8 := R.transF1 (R.symm 10 16 a0) u0; let u9 := R.transF1 a0 u3; let u10 := R.transF2 (R.symm 10 16 a0) u1; let u11 := of_f (fun u_h => c4283 u8 u_h a1); let u12 := of_f (fun u_h => c4216 u_h u9 u10); let u13 := R.transF2 (R.symm 6 20 u11) (R.symmF u2); let u14 := R.transF1 (R.symm 0 19 u12) (R.symmF u6); c4248 u13 u8 u14
  have c4348 : R.eq 10 20 = false → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4001; let u1 := hm4018; let u2 := hm4027; let u3 := hm4052; let u4 := hm4077; let u5 := hm4078; let u6 := hm4089; let u7 := hm4090; let u8 := hm4091; let u9 := hm4107; let u10 := hm4110; let u11 := hm4122; let u12 := hm4134; let u13 := hm4167; let u14 := hm4201; let u15 := of_t (fun u_h => c4347 u_h a1); let u16 := of_f (fun u_h => c4293 u_h u15 a1); let u17 := R.transF1 (R.symm 7 10 u16) (R.symmF u0); let u18 := R.transF2 (R.symm 7 10 u16) a0; let u19 := R.transF2 u16 u1; let u20 := of_f (fun u_h => c4253 u_h u15 u19); let u21 := R.transF1 (R.symm 6 16 u20) (R.symmF u11); let u22 := of_f (fun u_h => c4210 u18 u21 u_h); let u23 := R.transF1 (R.symm 8 20 u22) (R.symmF u2); let u24 := of_f (fun u_h => c4232 u_h a1 u23); let u25 := R.transF1 (R.symm 9 16 u24) u6; let u26 := R.transF1 (R.symm 9 16 u24) u9; let u27 := of_f (fun u_h => c4245 u25 u15 u_h); let u28 := R.symm 18 8 (r4_4 hr4009 u8 (R.symmF u26) (R.symmF u21) (R.symmF u7) u3); R.transC u28 (R.symm 10 18 u27) u17
  have c4349 : R.eq 9 20 = false → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4001; let u1 := hm4052; let u2 := hm4077; let u3 := hm4089; let u4 := hm4090; let u5 := hm4091; let u6 := hm4107; let u7 := hm4110; let u8 := hm4122; let u9 := hm4134; let u10 := hm4167; let u11 := hm4201; let u12 := of_t (fun u_h => c4344 u_h); let u13 := of_t (fun u_h => c4347 u_h a1); let u14 := of_f (fun u_h => c4348 u_h a1); let u15 := R.transF2 (R.symm 10 20 u14) (R.symmF u12); let u16 := of_f (fun u_h => c4253 u_h u13 u15); let u17 := of_f (fun u_h => c4232 u_h a1 a0); let u18 := of_f (fun u_h => c4293 u_h u13 a1); let u19 := R.transF1 (R.symm 6 16 u16) (R.symmF u8); let u20 := R.transF1 (R.symm 9 16 u17) u3; let u21 := R.transF1 (R.symm 9 16 u17) u6; let u22 := R.transF1 (R.symm 7 10 u18) (R.symmF u0); let u23 := of_f (fun u_h => c4245 u20 u13 u_h); let u24 := R.symm 18 8 (r4_4 hr4009 u5 (R.symmF u21) (R.symmF u19) (R.symmF u4) u1); R.transC u24 (R.symm 10 18 u23) u22
  have c4350 : R.eq 14 16 = false → False := fun a0 => let u0 := hm4026; let u1 := hm4027; let u2 := hm4063; let u3 := hm4107; let u4 := hm4122; let u5 := hm4134; let u6 := of_t (fun u_h => c4344 u_h); let u7 := of_f (fun u_h => c4349 u_h a0); let u8 := of_f (fun u_h => c4348 u_h a0); let u9 := R.transF2 (R.symm 10 20 u8) (R.symmF u6); let u10 := of_t (fun u_h => c4347 u_h a0); let u11 := of_f (fun u_h => c4253 u_h u10 u9); let u12 := R.transF1 (R.symm 9 20 u7) u1; let u13 := R.transF1 (R.symm 9 20 u7) u3; let u14 := R.transF1 (R.symm 9 20 u7) u2; let u15 := R.transF1 u8 u14; let u16 := R.transF1 u11 u0; let u17 := of_f (fun u_h => c4323 u13 u_h u12); let u18 := of_f (fun u_h => c4322 u16 u_h u15); R.transC u18 (R.symm 8 13 u17) u4
  exact let u0 := hm4004; let u1 := hm4017; let u2 := hm4026; let u3 := hm4063; let u4 := hm4070; let u5 := hm4077; let u6 := hm4134; let u7 := hm4152; let u8 := of_t (fun u_h => c4344 u_h); let u9 := of_f (fun u_h => c4350 u_h); let u10 := R.transF1 (R.symm 14 16 u9) u0; let u11 := R.transF1 (R.symm 14 16 u9) u1; let u12 := R.transF1 u9 u2; let u13 := R.transF1 (R.symm 14 16 u9) u5; let u14 := of_f (fun u_h => c4321 u_h u10 u11); let u15 := of_f (fun u_h => c4253 u10 u11 u_h); let u16 := R.transF2 u14 u6; let u17 := R.transF2 (R.symm 10 19 u15) u8; let u18 := R.transF1 u15 u7; let u19 := of_f (fun u_h => c4317 u_h u16 u13); let u20 := of_f (fun u_h => c4217 u_h u18 u12); let u21 := R.transF2 (R.symm 9 11 u19) u4; let u22 := R.transF2 (R.symm 4 10 u20) u17; c4255 u12 u22 u21

theorem bad24_14 : ¬ PathGood 2 4 (codeToTourney 7 36868) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 36868 c
  have hm3996 : R.eq 15 17 = false := hm2_of hnomono 0 6 2 rfl
  have hm4093 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4126 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm3999 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4073 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4100 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm4023 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4033 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4080 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4133 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4067 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4012 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4172 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4173 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4024 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4045 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4049 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4106 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm4058 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4134 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4078 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4015 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4014 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4046 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4108 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4144 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4010 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4155 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4061 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4077 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4110 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm4124 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4140 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4141 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4165 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4168 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4000 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4007 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4096 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4123 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4189 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4019 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4097 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4040 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hr3997 : R.eq 15 17 = false → R.eq 15 12 = false → R.eq 15 14 = false → R.eq 17 12 = false → R.eq 17 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 0 6 2 5 4 rfl
  have hr4020 : R.eq 15 20 = false → R.eq 15 14 = false → R.eq 15 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 0 6 5 4 2 rfl
  have hr4029 : R.eq 15 19 = false → R.eq 15 7 = false → R.eq 15 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 0 6 4 1 2 rfl
  have hr4050 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 4 1 2 0 rfl
  have hr4066 : R.eq 15 20 = false → R.eq 15 14 = false → R.eq 15 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 0 6 5 4 3 rfl
  have hr4075 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 5 3 2 0 rfl
  have hr4085 : R.eq 1 15 = false → R.eq 1 20 = false → R.eq 1 14 = false → R.eq 15 20 = false → R.eq 15 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 2 0 6 5 4 rfl
  have hr4095 : R.eq 10 15 = false → R.eq 10 18 = false → R.eq 10 4 = false → R.eq 15 18 = false → R.eq 15 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 0 6 3 1 rfl
  have hr4116 : R.eq 15 19 = false → R.eq 15 9 = false → R.eq 15 4 = false → R.eq 19 9 = false → R.eq 19 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 0 6 4 3 1 rfl
  have hr4138 : R.eq 12 14 = false → R.eq 12 9 = false → R.eq 12 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 2 5 4 3 0 rfl
  have hr4169 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 15 = false → R.eq 9 3 = false → R.eq 9 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 5 4 3 0 6 rfl
  have hr4179 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4183 : R.eq 10 15 = false → R.eq 10 19 = false → R.eq 10 9 = false → R.eq 15 19 = false → R.eq 15 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 0 6 4 3 rfl
  have hr4184 : R.eq 4 2 = false → R.eq 4 1 = false → R.eq 4 15 = false → R.eq 2 1 = false → R.eq 2 15 = false → R.eq 1 15 = false → False := hr4_of hnorain 3 1 2 0 6 rfl
  have hr4186 : R.eq 8 12 = false → R.eq 8 13 = false → R.eq 8 3 = false → R.eq 12 13 = false → R.eq 12 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 2 5 3 0 rfl
  have hr4191 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 5 4 1 0 rfl
  have hr4016 : R.eq 15 19 = false → R.eq 15 8 = false → R.eq 15 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 0 6 4 2 5 rfl
  have hr4034 : R.eq 15 18 = false → R.eq 15 5 = false → R.eq 15 12 = false → R.eq 18 5 = false → R.eq 18 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 0 6 3 2 5 rfl
  have hr4001 : R.eq 15 20 = false → R.eq 15 13 = false → R.eq 15 4 = false → R.eq 20 13 = false → R.eq 20 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 0 6 5 3 1 rfl
  have hr3998 : R.eq 12 14 = false → R.eq 12 6 = false → R.eq 12 15 = false → R.eq 14 6 = false → R.eq 14 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 2 5 4 0 6 rfl
  have hr4018 : R.eq 12 10 = false → R.eq 12 15 = false → R.eq 12 19 = false → R.eq 10 15 = false → R.eq 10 19 = false → R.eq 15 19 = false → False := hr4_of hnorain 2 5 0 6 4 rfl
  have hr4074 : R.eq 9 5 = false → R.eq 9 12 = false → R.eq 9 10 = false → R.eq 5 12 = false → R.eq 5 10 = false → R.eq 12 10 = false → False := hr4_of hnorain 4 3 2 5 0 rfl
  have hr4098 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr4047 : R.eq 9 4 = false → R.eq 9 0 = false → R.eq 9 15 = false → R.eq 4 0 = false → R.eq 4 15 = false → R.eq 0 15 = false → False := hr4_of hnorain 4 3 1 0 6 rfl
  have c4193 : R.eq 12 15 = false → R.eq 14 15 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4093; let u2 := hm4126; hr3997 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4196 : R.eq 8 15 = false → R.eq 14 15 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4073; let u2 := hm4100; hr4020 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4198 : R.eq 2 15 = false → R.eq 7 15 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4033; let u2 := hm4080; hr4029 u1 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u2)
  have c4209 : R.eq 1 7 = false → R.eq 1 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4080; let u2 := hm4133; hr4050 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4220 : R.eq 9 15 = false → R.eq 14 15 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4067; let u2 := hm4100; hr4066 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4224 : R.eq 1 13 = false → R.eq 1 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4172; let u2 := hm4173; hr4075 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4231 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4024; let u2 := hm4100; hr4085 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4239 : R.eq 4 10 = false → R.eq 10 18 = false → R.eq 4 15 = false → False := fun a0 a1 a2 => let u0 := hm4045; let u1 := hm4049; let u2 := hm4106; hr4095 u2 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u0)
  have c4251 : R.eq 4 15 = false → R.eq 9 15 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4058; let u2 := hm4134; hr4116 u0 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c4267 : R.eq 3 12 = false → R.eq 3 14 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4067; let u1 := hm4078; let u2 := hm4093; hr4138 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4292 : R.eq 3 14 = false → R.eq 9 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4067; let u2 := hm4078; hr4169 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4300 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4067; let u2 := hm4078; hr4179 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4304 : R.eq 9 10 = false → R.eq 10 19 = false → R.eq 9 15 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4106; let u2 := hm4134; hr4183 u1 a1 (R.symmF a0) u0 (R.symmF a2) (R.symmF u2)
  have c4305 : R.eq 1 4 = false → R.eq 2 15 = false → R.eq 4 15 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4024; let u2 := hm4133; hr4184 (R.symmF u0) (R.symmF a0) a2 (R.symmF u2) a1 u1
  have c4307 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4046; let u1 := hm4108; let u2 := hm4144; hr4186 u0 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u2)
  have c4311 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4010; let u2 := hm4155; hr4191 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4313 : R.eq 14 15 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4012; let u1 := hm4014; let u2 := hm4015; let u3 := hm4023; let u4 := hm4033; let u5 := hm4046; let u6 := hm4049; let u7 := hm4061; let u8 := hm4073; let u9 := hm4077; let u10 := hm4080; let u11 := hm4093; let u12 := hm4100; let u13 := hm4110; let u14 := hm4124; let u15 := hm4134; let u16 := hm4140; let u17 := hm4141; let u18 := hm4155; let u19 := hm4165; let u20 := hm4168; let u21 := hm4173; let u22 := R.transF1 a0 u2; let u23 := R.transF1 (R.symm 14 15 a0) u8; let u24 := R.transF1 (R.symm 14 15 a0) u11; let u25 := R.symm 19 12 (r4_4 hr4016 u4 (R.symmF u23) (R.symmF u24) (R.symmF u17) u5); let u26 := R.transF1 u25 u15; let u27 := of_f (fun u_h => c4267 u_h u22 u26); let u28 := R.transF2 u27 u7; let u29 := R.symm 15 5 (r4_1 hr4034 u6 (R.symmF u24) (R.symmF u9) (R.symmF u28) u20); let u30 := R.transF1 a0 u19; let u31 := R.transF1 (R.symm 14 15 a0) u18; let u32 := R.transF1 (R.symm 19 20 a1) u3; let u33 := R.transF1 (R.symm 12 19 u25) u13; let u34 := R.transF1 (R.symm 5 15 u29) (R.symmF u0); let u35 := of_f (fun u_h => c4198 u_h u31 u33); let u36 := of_f (fun u_h => c4311 u30 u_h u32); let u37 := R.transF1 (R.symm 2 15 u35) (R.symmF u1); let u38 := R.symm 20 4 (r4_4 hr4001 u12 (R.symmF u34) (R.symmF u37) (R.symmF u21) (R.symmF u14)); R.transC u36 (R.symm 4 20 u38) u16
  have c4314 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4007; let u2 := hm4033; let u3 := hm4046; let u4 := hm4073; let u5 := hm4093; let u6 := hm4096; let u7 := hm4100; let u8 := hm4106; let u9 := hm4123; let u10 := hm4141; let u11 := hm4189; let u12 := of_t (fun u_h => c4313 u_h a0); let u13 := R.transF1 a0 u0; let u14 := R.transF1 (R.symm 19 20 a0) u10; let u15 := of_f (fun u_h => c4196 u_h u12 u14); let u16 := R.transF1 (R.symm 8 15 u15) (R.symmF u3); let u17 := R.symm 12 6 (r4_1 hr3998 u5 u16 (R.symmF u1) u12 u6); let u18 := r4_2 hr4018 (R.symmF u11) u16 u8 u13 u2; R.transC u17 u18 u9
  have c4315 : R.eq 12 15 = false → R.eq 9 15 = true → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4007; let u2 := hm4010; let u3 := hm4014; let u4 := hm4015; let u5 := hm4019; let u6 := hm4033; let u7 := hm4046; let u8 := hm4049; let u9 := hm4058; let u10 := hm4061; let u11 := hm4077; let u12 := hm4080; let u13 := hm4093; let u14 := hm4096; let u15 := hm4097; let u16 := hm4100; let u17 := hm4106; let u18 := hm4123; let u19 := hm4124; let u20 := hm4126; let u21 := hm4133; let u22 := hm4140; let u23 := hm4141; let u24 := hm4165; let u25 := hm4168; let u26 := hm4173; let u27 := hm4189; let u28 := of_t (fun u_h => c4314 u_h); let u29 := R.transF1 (R.symm 9 15 a1) u9; let u30 := R.transF2 (R.symm 9 15 a1) (R.symmF a0); let u31 := R.symm 12 6 (r4_1 hr3998 u13 a0 (R.symmF u1) a2 u14); let u32 := of_f (fun u_h => c4193 a0 a2 u_h); let u33 := R.transF2 (R.symm 9 15 a1) (R.symmF u17); let u34 := R.transF1 (R.symm 9 15 a1) u15; let u35 := r4_4 hr4074 (R.symmF u15) u30 u33 u25 (R.symmF u27); let u36 := R.transF2 u31 u18; let u37 := R.symm 15 8 (r4_1 hr4016 u6 (R.symmF a0) (R.symmF u23) (R.symmF u36) u7); let u38 := R.transF1 u32 u5; let u39 := R.symm 18 12 (r4_4 hr4034 u8 (R.symmF u34) (R.symmF a0) (R.symmF u11) u25); let u40 := R.transF2 u35 u11; let u41 := r4_4 hr4018 (R.symmF u27) a0 u36 u17 u6; let u42 := R.transF1 u37 u24; let u43 := R.transF1 u37 u4; let u44 := of_f (fun u_h => c4231 u38 u_h a2); let u45 := R.transF2 (R.symm 1 20 u44) (R.symmF u28); let u46 := R.transF1 u39 u10; let u47 := of_f (fun u_h => c4307 u43 u46 u_h); let u48 := of_f (fun u_h => c4239 u_h u40 u29); let u49 := R.transF1 (R.symm 8 13 u47) u42; let u50 := R.transF2 (R.symm 4 10 u48) u0; let u51 := R.trans 4 10 19 u48 u41; let u52 := R.transF1 (R.symm 4 19 u51) u3; let u53 := of_f (fun u_h => c4209 u_h u45 u52); let u54 := R.transF1 u53 u2; let u55 := R.symm 20 0 (r4_2 hr4098 (R.symmF u26) (R.symmF u50) (R.symmF u19) (R.symmF u49) (R.symmF u22)); R.transC u55 (R.symm 1 20 u44) u54
  have c4316 : R.eq 14 15 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4040; let u1 := hm4046; let u2 := hm4058; let u3 := hm4067; let u4 := hm4073; let u5 := hm4100; let u6 := hm4108; let u7 := hm4110; let u8 := hm4124; let u9 := hm4173; let u10 := of_f (fun u_h => c4220 u_h a0 a1); let u11 := of_f (fun u_h => c4315 u_h u10 a0); let u12 := R.transF1 (R.symm 9 15 u10) u2; let u13 := R.transF1 (R.symm 12 15 u11) u7; let u14 := R.transF1 (R.symm 12 15 u11) u1; let u15 := of_f (fun u_h => c4196 u14 a0 u_h); let u16 := R.transF1 (R.symm 12 15 u11) (R.symmF u6); let u17 := of_f (fun u_h => c4305 u_h u13 u12); let u18 := R.transF1 (R.symm 8 20 u15) u0; let u19 := R.symm 20 4 (r4_4 hr4001 u5 (R.symmF u16) (R.symmF u12) (R.symmF u9) (R.symmF u8)); R.transC u17 u19 u18
  have c4317 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4015; let u1 := hm4033; let u2 := hm4046; let u3 := hm4073; let u4 := hm4093; let u5 := hm4134; let u6 := hm4141; let u7 := of_t (fun u_h => c4314 u_h); let u8 := of_f (fun u_h => c4316 u_h a0); let u9 := R.transF1 (R.symm 14 15 u8) u3; let u10 := R.transF1 (R.symm 14 15 u8) u4; let u11 := R.symm 19 12 (r4_4 hr4016 u1 (R.symmF u9) (R.symmF u10) (R.symmF u6) u2); let u12 := R.transF1 u8 u0; let u13 := R.transF2 (R.symm 12 19 u11) u7; let u14 := R.transF1 u11 u5; let u15 := of_f (fun u_h => c4300 u12 u_h a0); let u16 := of_f (fun u_h => c4267 u_h u12 u14); R.transC (R.symm 3 12 u16) u15 u13
  have c4330 : R.eq 14 15 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4033; let u2 := hm4046; let u3 := hm4073; let u4 := hm4093; let u5 := hm4100; let u6 := hm4141; let u7 := hm4189; let u8 := of_f (fun u_h => c4317 u_h); let u9 := R.transF2 (R.symm 9 20 u8) (R.symmF u0); let u10 := R.transF2 (R.symm 9 20 u8) (R.symmF u5); let u11 := of_f (fun u_h => c4304 u9 u_h u10); let u12 := R.transF1 (R.symm 10 19 u11) (R.symmF u7); let u13 := R.transF1 (R.symm 14 15 a0) u3; let u14 := R.transF1 (R.symm 14 15 a0) u4; hr4016 u1 (R.symmF u13) (R.symmF u14) (R.symmF u6) (R.symmF u12) u2
  exact let u0 := hm4010; let u1 := hm4014; let u2 := hm4040; let u3 := hm4058; let u4 := hm4073; let u5 := hm4080; let u6 := hm4093; let u7 := hm4097; let u8 := hm4100; let u9 := hm4124; let u10 := hm4133; let u11 := hm4134; let u12 := hm4140; let u13 := hm4165; let u14 := hm4172; let u15 := hm4173; let u16 := of_t (fun u_h => c4314 u_h); let u17 := of_f (fun u_h => c4317 u_h); let u18 := R.transF2 (R.symm 9 20 u17) (R.symmF u8); let u19 := R.transF1 (R.symm 9 20 u17) u7; let u20 := of_t (fun u_h => c4330 u_h); let u21 := of_f (fun u_h => c4292 u_h u18 u20); let u22 := R.transF2 (R.symm 3 14 u21) (R.symmF u6); let u23 := R.transF2 (R.symm 3 14 u21) (R.symmF u4); let u24 := of_f (fun u_h => c4307 u23 u22 u_h); let u25 := R.transF2 (R.symm 8 13 u24) u15; let u26 := R.transF1 (R.symm 8 13 u24) u2; let u27 := R.transF1 u24 u9; let u28 := of_f (fun u_h => c4196 u_h u20 u25); let u29 := of_f (fun u_h => c4224 u26 u_h u19); let u30 := R.transF1 (R.symm 8 15 u28) u27; let u31 := R.transF2 (R.symm 1 20 u29) (R.symmF u16); let u32 := R.trans 1 20 9 u29 (R.symm 9 20 u17); let u33 := of_f (fun u_h => c4251 u30 u18 u_h); let u34 := R.symm 9 0 (r4_1 hr4047 (R.symmF u3) u18 (R.symmF u12) u30 u13); let u35 := R.transF1 (R.symm 4 19 u33) u1; let u36 := R.trans 0 9 1 u34 (R.symm 1 9 u32); let u37 := of_f (fun u_h => c4209 u_h u31 u35); R.transC u36 u37 u0

theorem bad24_15 : ¬ PathGood 2 4 (codeToTourney 7 69634) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 69634 c
  have hm3999 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4152 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm4180 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4040 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4102 : R.eq 11 12 = false := R.symmF (hm2_of hnomono 2 5 1 rfl)
  have hm4141 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4052 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4108 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4140 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4041 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4073 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4060 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4124 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4056 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4077 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4091 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4161 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4034 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4057 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4122 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4079 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4136 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4000 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4025 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4031 : R.eq 16 17 = false := hm2_of hnomono 1 6 2 rfl
  have hm4055 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4066 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4078 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4095 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4125 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4128 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4150 : R.eq 1 12 = false := hm2_of hnomono 0 2 5 rfl
  have hm4169 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4184 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4072 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4142 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4037 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4005 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4015 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4069 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4123 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4137 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4151 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4167 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4003 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hr4042 : R.eq 16 20 = false → R.eq 16 10 = false → R.eq 16 1 = false → R.eq 20 10 = false → R.eq 20 1 = false → R.eq 10 1 = false → False := hr4_of hnorain 1 6 5 0 2 rfl
  have hr4067 : R.eq 19 8 = false → R.eq 19 12 = false → R.eq 19 11 = false → R.eq 8 12 = false → R.eq 8 11 = false → R.eq 12 11 = false → False := hr4_of hnorain 6 4 2 5 1 rfl
  have hr4081 : R.eq 9 4 = false → R.eq 9 0 = false → R.eq 9 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 4 3 1 0 2 rfl
  have hr4087 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr4097 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 5 1 0 2 rfl
  have hr4119 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 16 = false → R.eq 8 2 = false → R.eq 8 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 5 4 2 1 6 rfl
  have hr4104 : R.eq 8 12 = false → R.eq 8 11 = false → R.eq 8 0 = false → R.eq 12 11 = false → R.eq 12 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 4 2 5 1 0 rfl
  have hr4110 : R.eq 18 5 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 5 12 = false → R.eq 5 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 6 3 2 5 4 rfl
  have hr4116 : R.eq 16 19 = false → R.eq 16 6 = false → R.eq 16 1 = false → R.eq 19 6 = false → R.eq 19 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 1 6 4 0 2 rfl
  have hr4126 : R.eq 1 2 = false → R.eq 1 16 = false → R.eq 1 18 = false → R.eq 2 16 = false → R.eq 2 18 = false → R.eq 16 18 = false → False := hr4_of hnorain 0 2 1 6 3 rfl
  have hr4155 : R.eq 8 12 = false → R.eq 8 11 = false → R.eq 8 16 = false → R.eq 12 11 = false → R.eq 12 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 4 2 5 1 6 rfl
  have hr4188 : R.eq 16 17 = false → R.eq 16 12 = false → R.eq 16 14 = false → R.eq 17 12 = false → R.eq 17 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 1 6 2 5 4 rfl
  have hr4053 : R.eq 5 2 = false → R.eq 5 16 = false → R.eq 5 20 = false → R.eq 2 16 = false → R.eq 2 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 3 2 1 6 5 rfl
  have hr4172 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4158 : R.eq 18 5 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 5 2 = false → R.eq 5 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 3 2 1 0 rfl
  have hr4183 : R.eq 13 3 = false → R.eq 13 1 = false → R.eq 13 2 = false → R.eq 3 1 = false → R.eq 3 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 5 3 0 2 1 rfl
  have hr4043 : R.eq 12 14 = false → R.eq 12 7 = false → R.eq 12 16 = false → R.eq 14 7 = false → R.eq 14 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 2 5 4 1 6 rfl
  have hr4020 : R.eq 18 4 = false → R.eq 18 0 = false → R.eq 18 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 3 1 0 2 rfl
  have hr4026 : R.eq 16 19 = false → R.eq 16 8 = false → R.eq 16 12 = false → R.eq 19 8 = false → R.eq 19 12 = false → R.eq 8 12 = false → False := hr4_of hnorain 1 6 4 2 5 rfl
  have hr4036 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 4 2 1 0 rfl
  have c4195 : R.eq 1 16 = false → R.eq 1 20 = false → R.eq 10 16 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4152; let u2 := hm4180; hr4042 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4206 : R.eq 8 11 = false → R.eq 11 19 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4040; let u1 := hm4102; let u2 := hm4141; hr4067 (R.symmF u2) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u1)
  have c4213 : R.eq 0 9 = false → R.eq 1 4 = false → R.eq 1 9 = false → False := fun a0 a1 a2 => let u0 := hm4052; let u1 := hm4108; let u2 := hm4140; hr4081 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4219 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4041; let u2 := hm4073; hr4087 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4225 : R.eq 0 20 = false → R.eq 1 11 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4060; let u1 := hm4108; let u2 := hm4124; hr4097 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4227 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4041; let u1 := hm4056; let u2 := hm4073; let u3 := hm4180; let u4 := r4_4 hr4119 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) u1; let u5 := R.transF2 (R.symm 8 16 u4) u3; c4219 a0 a1 u5
  have c4230 : R.eq 0 8 = false → R.eq 0 12 = false → R.eq 8 11 = false → False := fun a0 a1 a2 => let u0 := hm4040; let u1 := hm4102; let u2 := hm4124; hr4104 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4234 : R.eq 5 14 = false → R.eq 12 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4077; let u1 := hm4091; let u2 := hm4161; hr4110 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4240 : R.eq 1 16 = false → R.eq 1 19 = false → R.eq 6 16 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4057; let u2 := hm4122; hr4116 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4243 : R.eq 2 14 = false → R.eq 8 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4041; let u1 := hm4056; let u2 := hm4073; hr4119 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c4246 : R.eq 1 16 = false → R.eq 1 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4056; let u1 := hm4079; let u2 := hm4136; hr4126 u2 a0 a1 u0 a2 u1
  have c4266 : R.eq 8 11 = false → R.eq 8 16 = false → R.eq 12 16 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4040; let u2 := hm4102; hr4155 u1 a0 a1 (R.symmF u2) a2 u0
  have c4267 : R.eq 8 16 = false → R.eq 14 16 = false → R.eq 8 20 = false → False := fun a0 a1 _ => let u0 := hm3998; let u1 := hm4025; let u2 := hm4031; let u3 := hm4055; let u4 := hm4056; let u5 := hm4066; let u6 := hm4078; let u7 := hm4079; let u8 := hm4091; let u9 := hm4095; let u10 := hm4125; let u11 := hm4128; let u12 := hm4136; let u13 := hm4150; let u14 := hm4152; let u15 := hm4161; let u16 := hm4169; let u17 := hm4180; let u18 := hm4184; let u19 := of_f (fun u_h => c4243 u_h a0 a1); let u20 := R.transF2 u19 u1; let u21 := R.transF1 (R.symm 2 14 u19) (R.symmF u11); let u22 := R.symm 16 12 (r4_1 hr4188 u2 (R.symmF a1) (R.symmF u10) (R.symmF u20) u8); let u23 := R.transF1 (R.symm 12 16 u22) u13; let u24 := R.transF1 (R.symm 12 16 u22) u18; let u25 := R.transF1 (R.symm 12 16 u22) u15; let u26 := R.transF2 (R.symm 12 16 u22) u7; let u27 := of_f (fun u_h => c4195 u23 u_h u24); let u28 := of_f (fun u_h => c4234 u21 u26 u_h); let u29 := R.transF1 (R.symm 1 20 u27) (R.symmF u16); let u30 := R.transF1 (R.symm 1 20 u27) (R.symmF u12); let u31 := R.transF1 u28 u3; let u32 := r4_2 hr4053 (R.symmF u11) u25 u4 u30 u17; let u33 := R.symm 20 9 (r4_1 hr4172 (R.symmF u0) (R.symmF u29) (R.symmF u5) (R.symmF u31) (R.symmF u6)); R.transC u32 (R.symm 9 20 u33) u9
  have c4269 : R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4072; let u1 := hm4077; let u2 := hm4128; hr4158 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4280 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4066; let u2 := hm4078; hr4172 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4290 : R.eq 1 13 = false → R.eq 2 3 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm4136; let u1 := hm4142; let u2 := hm4169; hr4183 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4294 : R.eq 12 16 = false → R.eq 14 16 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4031; let u1 := hm4091; let u2 := hm4125; hr4188 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4298 : R.eq 2 18 = false → R.eq 0 18 = false → R.eq 1 16 = false → R.eq 1 9 = false → False := fun a0 a1 a2 a3 => let u0 := hm4037; let u1 := hm4095; let u2 := hm4108; let u3 := hm4136; let u4 := hm4140; let u5 := of_f (fun u_h => c4269 u_h a1 a0); let u6 := of_f (fun u_h => c4246 a2 u_h a0); let u7 := R.transF2 (R.symm 0 5 u5) u1; let u8 := R.transF2 (R.symm 1 18 u6) (R.symmF u0); c4213 u7 u8 a3
  have c4299 : R.eq 8 20 = false → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4005; let u2 := hm4015; let u3 := hm4025; let u4 := hm4037; let u5 := hm4040; let u6 := hm4055; let u7 := hm4069; let u8 := hm4072; let u9 := hm4079; let u10 := hm4091; let u11 := hm4102; let u12 := hm4108; let u13 := hm4123; let u14 := hm4124; let u15 := hm4136; let u16 := hm4137; let u17 := hm4140; let u18 := hm4141; let u19 := hm4151; let u20 := hm4167; let u21 := hm4180; let u22 := of_f (fun u_h => c4267 u_h a1 a0); let u23 := R.transF2 (R.symm 8 16 u22) u9; let u24 := R.transF2 (R.symm 8 16 u22) (R.symmF u0); let u25 := R.transF1 (R.symm 8 16 u22) (R.symmF u5); let u26 := of_f (fun u_h => c4294 u25 a1 u_h); let u27 := R.symm 12 7 (r4_1 hr4043 u10 u25 (R.symmF u19) a1 u7); let u28 := R.transF1 u26 u3; let u29 := R.transF1 (R.symm 7 12 u27) u1; let u30 := R.transF2 u27 u2; let u31 := of_f (fun u_h => c4227 u28 u_h a1); let u32 := of_f (fun u_h => c4230 u_h u29 u24); let u33 := of_f (fun u_h => c4206 u24 u_h u30); let u34 := R.transF1 (R.symm 2 20 u31) u8; let u35 := R.transF1 (R.symm 2 20 u31) u15; let u36 := R.transF2 (R.symm 2 20 u31) (R.symmF u20); let u37 := R.transF2 (R.symm 0 8 u32) u23; let u38 := R.trans 0 8 16 u32 u22; let u39 := R.transF1 (R.symm 0 16 u38) (R.symmF u12); let u40 := R.transF1 u33 u16; let u41 := of_f (fun u_h => c4225 u34 u_h u35); let u42 := R.transF2 (R.symm 1 11 u41) (R.symmF u40); let u43 := of_f (fun u_h => c4298 u_h u37 u39 u42); let u44 := R.transF1 (R.symm 2 18 u43) u15; let u45 := R.transF2 (R.symm 2 18 u43) (R.symmF u6); let u46 := R.symm 4 1 (r4_4 hr4020 (R.symmF u4) (R.symmF u37) (R.symmF u44) (R.symmF u17) u12); let u47 := of_f (fun u_h => c4290 u_h u45 u36); R.transC (R.symm 1 4 u46) u47 u13
  have c4300 : R.eq 14 16 = false → False := fun a0 => let u0 := hm4041; let u1 := hm4055; let u2 := hm4056; let u3 := hm4060; let u4 := hm4079; let u5 := hm4095; let u6 := hm4128; let u7 := hm4150; let u8 := hm4152; let u9 := hm4161; let u10 := hm4169; let u11 := hm4180; let u12 := hm4184; let u13 := of_f (fun u_h => c4299 u_h a0); let u14 := R.transF2 (R.symm 8 20 u13) (R.symmF u11); let u15 := R.transF1 (R.symm 8 20 u13) u0; let u16 := R.transF2 (R.symm 8 20 u13) (R.symmF u3); let u17 := of_f (fun u_h => c4266 u16 u14 u_h); let u18 := of_f (fun u_h => c4243 u_h u14 a0); let u19 := R.transF1 (R.symm 12 16 u17) u7; let u20 := R.transF1 (R.symm 12 16 u17) u12; let u21 := R.transF1 (R.symm 12 16 u17) u9; let u22 := R.transF2 (R.symm 12 16 u17) u4; let u23 := R.transF1 (R.symm 2 14 u18) (R.symmF u6); let u24 := of_f (fun u_h => c4195 u19 u_h u20); let u25 := r4_2 hr4053 (R.symmF u6) u21 u2 u15 u11; let u26 := of_f (fun u_h => c4234 u23 u22 u_h); let u27 := R.transF1 (R.symm 1 20 u24) (R.symmF u10); let u28 := R.transF1 (R.symm 5 20 u25) (R.symmF u5); let u29 := R.transF1 u26 u1; c4280 u29 u27 u28
  exact let u0 := hm4003; let u1 := hm4040; let u2 := hm4041; let u3 := hm4056; let u4 := hm4057; let u5 := hm4072; let u6 := hm4073; let u7 := hm4091; let u8 := hm4108; let u9 := hm4122; let u10 := hm4124; let u11 := hm4141; let u12 := hm4150; let u13 := of_f (fun u_h => c4300 u_h); let u14 := R.transF1 (R.symm 14 16 u13) u0; let u15 := R.transF1 u13 u3; let u16 := R.transF1 (R.symm 14 16 u13) u6; let u17 := R.transF1 (R.symm 14 16 u13) u7; let u18 := of_f (fun u_h => c4266 u_h u16 u17); let u19 := R.symm 19 12 (r4_4 hr4026 u4 (R.symmF u16) (R.symmF u17) (R.symmF u11) u1); let u20 := R.transF1 u18 u10; let u21 := R.transF1 (R.symm 12 19 u19) u12; let u22 := R.symm 14 0 (r4_2 hr4036 (R.symmF u6) (R.symmF u15) (R.symmF u2) (R.symmF u20) (R.symmF u5)); let u23 := of_f (fun u_h => c4240 u_h u21 u14); let u24 := R.trans 0 14 16 u22 u13; R.transC u24 (R.symm 1 16 u23) u8

theorem bad24_16 : ¬ PathGood 2 4 (codeToTourney 7 131077) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 131077 c
  have hm4004 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4020 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4090 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm3994 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4012 : R.eq 2 17 = false := hm2_of hnomono 1 2 6 rfl
  have hm4050 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4109 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4122 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4044 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4080 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4008 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4064 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4083 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4040 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4061 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4017 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4045 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4069 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4013 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4082 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4120 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4000 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4041 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4107 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4081 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4126 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4097 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4070 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4099 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4029 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4031 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4048 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4049 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4091 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4119 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4071 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4003 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hr4014 : R.eq 18 4 = false → R.eq 18 2 = false → R.eq 18 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 3 1 2 0 rfl
  have hr4063 : R.eq 2 17 = false → R.eq 2 20 = false → R.eq 2 14 = false → R.eq 17 20 = false → R.eq 17 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 1 2 6 5 4 rfl
  have hr4051 : R.eq 7 2 = false → R.eq 7 17 = false → R.eq 7 20 = false → R.eq 2 17 = false → R.eq 2 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 4 1 2 6 5 rfl
  have hr4037 : R.eq 0 2 = false → R.eq 0 17 = false → R.eq 0 18 = false → R.eq 2 17 = false → R.eq 2 18 = false → R.eq 17 18 = false → False := hr4_of hnorain 0 1 2 6 3 rfl
  have hr4039 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 2 6 4 1 rfl
  have hr4068 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4074 : R.eq 0 2 = false → R.eq 0 17 = false → R.eq 0 19 = false → R.eq 2 17 = false → R.eq 2 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 0 1 2 6 4 rfl
  have hr4084 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4085 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 4 2 0 1 rfl
  have hr4092 : R.eq 5 17 = false → R.eq 5 20 = false → R.eq 5 14 = false → R.eq 17 20 = false → R.eq 17 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 3 2 6 5 4 rfl
  have hr4095 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4102 : R.eq 0 2 = false → R.eq 0 17 = false → R.eq 0 20 = false → R.eq 2 17 = false → R.eq 2 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 0 1 2 6 5 rfl
  have hr4104 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 2 6 5 4 0 rfl
  have hr4105 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4110 : R.eq 17 19 = false → R.eq 17 6 = false → R.eq 17 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 2 6 4 0 1 rfl
  have hr4113 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr4116 : R.eq 7 2 = false → R.eq 7 17 = false → R.eq 7 18 = false → R.eq 2 17 = false → R.eq 2 18 = false → R.eq 17 18 = false → False := hr4_of hnorain 4 1 2 6 3 rfl
  have hr4125 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 5 3 0 1 rfl
  have hr4007 : R.eq 9 3 = false → R.eq 9 0 = false → R.eq 9 2 = false → R.eq 3 0 = false → R.eq 3 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 4 3 0 1 2 rfl
  have hr4058 : R.eq 9 5 = false → R.eq 9 1 = false → R.eq 9 0 = false → R.eq 5 1 = false → R.eq 5 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 3 2 0 1 rfl
  have hr4011 : R.eq 18 5 = false → R.eq 18 1 = false → R.eq 18 0 = false → R.eq 5 1 = false → R.eq 5 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 3 2 0 1 rfl
  have c4134 : R.eq 1 4 = false → R.eq 1 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4020; let u2 := hm4090; hr4014 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4135 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4012; let u2 := hm4050; let u3 := hm4109; let u4 := hm4122; let u5 := R.symm 17 14 (r4_4 hr4063 u1 a1 a0 u4 (R.symmF u0)); let u6 := R.transF1 (R.symm 14 17 u5) u3; hr4051 (R.symmF u2) u6 a2 u1 a1 u4
  have c4147 : R.eq 0 17 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4044; let u2 := hm4080; hr4037 u1 a0 a1 u0 a2 u2
  have c4149 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4064; let u2 := hm4083; hr4039 u2 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u0)
  have c4162 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4012; let u2 := hm4122; hr4063 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4166 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4040; let u2 := hm4122; hr4068 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4169 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4044; let u2 := hm4064; hr4074 u1 a0 a1 u0 a2 u2
  have c4175 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4040; let u2 := hm4061; hr4084 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4176 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4045; let u2 := hm4069; hr4085 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4181 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4013; let u2 := hm4122; hr4092 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4184 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4082; let u2 := hm4120; hr4095 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4189 : R.eq 0 17 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4044; let u2 := hm4122; hr4102 u1 a0 a1 u0 a2 u2
  have c4191 : R.eq 6 17 = false → R.eq 6 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3994; let u1 := hm4000; let u2 := hm4122; hr4104 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4192 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4041; let u1 := hm4069; let u2 := hm4107; hr4105 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4195 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 6 17 = false → False := fun a0 a1 a2 => let u0 := hm4064; let u1 := hm4081; let u2 := hm4126; hr4110 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4198 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4069; let u2 := hm4097; hr4113 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4200 : R.eq 2 18 = false → R.eq 7 17 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4050; let u2 := hm4080; hr4116 (R.symmF u1) a1 a2 u0 a0 u2
  have c4206 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4070; let u1 := hm4099; let u2 := hm4120; hr4125 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4209 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4122; let u2 := of_f (fun u_h => c4166 a1 u_h a2); let u3 := of_f (fun u_h => c4175 u_h a0 a2); R.transC u3 u2 u0
  have c4211 : R.eq 18 20 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4012; let u1 := hm4013; let u2 := hm4020; let u3 := hm4029; let u4 := hm4031; let u5 := hm4044; let u6 := hm4048; let u7 := hm4049; let u8 := hm4061; let u9 := hm4069; let u10 := hm4070; let u11 := hm4080; let u12 := hm4081; let u13 := hm4090; let u14 := hm4091; let u15 := hm4119; let u16 := hm4122; let u17 := hm4126; let u18 := R.transF1 (R.symm 18 20 a0) u6; let u19 := R.transF1 (R.symm 19 20 a1) u12; let u20 := R.transF1 (R.symm 19 20 a1) u14; let u21 := of_f (fun u_h => c4175 u_h u18 u20); let u22 := of_f (fun u_h => c4209 u18 u_h u20); let u23 := R.transF1 u22 u0; let u24 := R.transF2 u21 u1; let u25 := of_f (fun u_h => c4191 u_h u19 u24); let u26 := R.transF1 (R.symm 6 17 u25) u17; let u27 := R.transF1 u22 u26; let u28 := R.symm 3 2 (r4_4 hr4007 (R.symmF u7) (R.symmF u27) (R.symmF u23) (R.symmF u10) u5); let u29 := R.transF2 (R.symm 2 3 u28) u4; let u30 := of_f (fun u_h => c4147 u26 u_h u29); let u31 := R.transF1 (R.symm 0 18 u30) (R.symmF u9); let u32 := R.transF2 (R.symm 0 18 u30) (R.symmF u6); let u33 := of_f (fun u_h => c4134 u_h u31 u29); let u34 := R.symm 9 1 (r4_1 hr4058 (R.symmF u8) (R.symmF u27) (R.symmF u15) (R.symmF u32) (R.symmF u9)); R.transC (R.symm 1 4 u33) u34 u3
  have c4212 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4008; let u2 := hm4012; let u3 := hm4044; let u4 := hm4050; let u5 := hm4080; let u6 := hm4083; let u7 := hm4090; let u8 := hm4107; let u9 := hm4109; let u10 := hm4126; let u11 := R.transF1 (R.symm 14 17 a0) u0; let u12 := R.transF1 a0 u2; let u13 := R.transF1 (R.symm 14 17 a0) u9; let u14 := of_t (fun u_h => c4211 u_h a1); let u15 := R.transF1 (R.symm 19 20 a1) u1; let u16 := of_f (fun u_h => c4135 u12 u_h u15); let u17 := R.transF1 (R.symm 2 20 u16) u3; let u18 := R.transF1 (R.symm 2 20 u16) u7; let u19 := R.transF2 (R.symm 2 20 u16) (R.symmF u14); let u20 := of_f (fun u_h => c4192 u_h u17 u18); let u21 := of_f (fun u_h => c4200 u19 u13 u_h); let u22 := R.transF2 (R.symm 0 12 u20) u6; let u23 := of_f (fun u_h => c4195 u22 u_h u11); let u24 := of_f (fun u_h => c4147 u22 u_h u19); let u25 := R.trans 12 0 19 (R.symm 0 12 u20) u23; let u26 := R.trans 0 18 7 u24 (R.symm 7 18 u21); let u27 := R.transF1 u25 u1; R.transC (R.symm 0 7 u26) u20 u27
  have c4213 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4012; let u1 := hm4020; let u2 := hm4029; let u3 := hm4031; let u4 := hm4044; let u5 := hm4048; let u6 := hm4049; let u7 := hm4061; let u8 := hm4069; let u9 := hm4070; let u10 := hm4080; let u11 := hm4081; let u12 := hm4090; let u13 := hm4091; let u14 := hm4119; let u15 := hm4122; let u16 := hm4126; let u17 := of_t (fun u_h => c4212 u_h a0); let u18 := R.transF1 (R.symm 19 20 a0) u11; let u19 := R.transF1 (R.symm 19 20 a0) u13; let u20 := of_f (fun u_h => c4191 u_h u18 u17); let u21 := of_f (fun u_h => c4166 u_h u17 u19); let u22 := R.transF1 (R.symm 6 17 u20) u16; let u23 := R.transF1 u21 u22; let u24 := R.transF1 u21 u0; let u25 := R.symm 3 2 (r4_4 hr4007 (R.symmF u6) (R.symmF u23) (R.symmF u24) (R.symmF u9) u4); let u26 := R.transF2 (R.symm 2 3 u25) u3; let u27 := of_f (fun u_h => c4147 u22 u_h u26); let u28 := R.transF1 (R.symm 0 18 u27) (R.symmF u8); let u29 := R.transF2 (R.symm 0 18 u27) (R.symmF u5); let u30 := of_f (fun u_h => c4134 u_h u28 u26); let u31 := R.symm 9 1 (r4_1 hr4058 (R.symmF u7) (R.symmF u23) (R.symmF u14) (R.symmF u29) (R.symmF u8)); R.transC (R.symm 1 4 u30) u31 u2
  have c4214 : R.eq 2 20 = true → R.eq 12 19 = false → False := fun a0 a1 => let u0 := hm4044; let u1 := hm4083; let u2 := hm4090; let u3 := hm4107; let u4 := of_t (fun u_h => c4213 u_h); let u5 := R.transF1 (R.symm 2 20 a0) u0; let u6 := R.transF1 (R.symm 2 20 a0) u2; let u7 := of_f (fun u_h => c4192 u_h u5 u6); let u8 := R.transF2 (R.symm 0 12 u7) a1; let u9 := R.transF2 (R.symm 2 20 a0) (R.symmF u4); let u10 := R.transF2 (R.symm 0 12 u7) u1; c4169 u10 u8 u9
  have c4217 : R.eq 18 20 = false → R.eq 2 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4031; let u1 := hm4040; let u2 := hm4044; let u3 := hm4048; let u4 := hm4049; let u5 := hm4061; let u6 := hm4069; let u7 := hm4070; let u8 := hm4071; let u9 := hm4080; let u10 := hm4090; let u11 := hm4119; let u12 := hm4122; let u13 := of_f (fun u_h => c4162 u_h a1 a2); let u14 := R.transF1 (R.symm 2 14 u13) u2; let u15 := R.transF1 (R.symm 2 14 u13) u10; let u16 := R.transF2 (R.symm 2 14 u13) (R.symmF u1); let u17 := of_f (fun u_h => c4176 u_h u14 u15); let u18 := R.transF2 (R.symm 0 8 u17) u8; let u19 := of_f (fun u_h => c4189 u18 u_h a1); let u20 := R.transF2 (R.symm 0 20 u19) (R.symmF a0); let u21 := of_f (fun u_h => c4147 u18 u20 u_h); let u22 := R.transF1 (R.symm 2 18 u21) u10; let u23 := R.symm 5 0 (r4_4 hr4011 (R.symmF u3) (R.symmF u22) (R.symmF u20) (R.symmF u11) (R.symmF u6)); let u24 := R.transF2 (R.symm 2 18 u21) (R.symmF u0); let u25 := R.transF2 (R.symm 0 5 u23) u5; hr4007 (R.symmF u4) (R.symmF u25) (R.symmF u16) (R.symmF u7) (R.symmF u24) u2
  have c4218 : R.eq 2 20 = false → R.eq 14 17 = false → False := fun a0 a1 => let u0 := hm4003; let u1 := hm4020; let u2 := hm4048; let u3 := hm4120; let u4 := hm4122; let u5 := of_f (fun u_h => c4162 u_h a0 a1); let u6 := of_f (fun u_h => c4217 u_h a0 a1); let u7 := R.transF1 (R.symm 18 20 u6) u2; let u8 := R.transF1 (R.symm 18 20 u6) u1; let u9 := of_f (fun u_h => c4181 u_h u7 a1); let u10 := of_f (fun u_h => c4184 u_h a0 u8); let u11 := R.transF1 (R.symm 5 14 u9) (R.symmF u0); R.transC (R.symm 2 13 u10) u5 u11
  have c4219 : R.eq 18 20 = true → R.eq 2 20 = true → False := fun a0 a1 => let u0 := hm4003; let u1 := hm4031; let u2 := hm4044; let u3 := hm4048; let u4 := hm4069; let u5 := hm4090; let u6 := hm4119; let u7 := R.transF1 (R.symm 2 20 a1) u2; let u8 := R.transF1 (R.symm 2 20 a1) u5; let u9 := R.transF1 a0 u7; let u10 := R.transF1 a0 u8; let u11 := R.transF1 (R.symm 18 20 a0) u1; let u12 := R.symm 5 0 (r4_4 hr4011 (R.symmF u3) (R.symmF u10) (R.symmF u9) (R.symmF u6) (R.symmF u4)); let u13 := of_f (fun u_h => c4206 u_h u7 u11); R.transC (R.symm 0 5 u12) u13 u0
  have c4220 : R.eq 14 17 = false → False := fun a0 => let u0 := hm4020; let u1 := hm4029; let u2 := hm4044; let u3 := hm4048; let u4 := hm4061; let u5 := hm4064; let u6 := hm4069; let u7 := hm4080; let u8 := hm4090; let u9 := hm4091; let u10 := hm4107; let u11 := hm4119; let u12 := of_f (fun u_h => c4218 u_h a0); let u13 := R.transF1 (R.symm 2 20 u12) u2; let u14 := R.transF1 (R.symm 2 20 u12) u8; let u15 := of_t (fun u_h => c4219 u_h u12); let u16 := of_f (fun u_h => c4214 u12 u_h); let u17 := R.transF2 (R.symm 2 20 u12) (R.symmF u15); let u18 := of_f (fun u_h => c4192 u_h u13 u14); let u19 := R.trans 0 12 19 u18 u16; let u20 := R.transF2 (R.symm 0 19 u19) (R.symmF u5); let u21 := of_f (fun u_h => c4147 u20 u_h u17); let u22 := R.transF1 u16 u9; let u23 := R.transF2 (R.symm 0 12 u18) (R.symmF u22); let u24 := R.transF1 (R.symm 0 18 u21) (R.symmF u6); let u25 := R.transF2 (R.symm 0 18 u21) (R.symmF u3); let u26 := of_f (fun u_h => c4134 u_h u24 u17); let u27 := R.symm 9 1 (r4_1 hr4058 (R.symmF u4) (R.symmF u23) (R.symmF u11) (R.symmF u25) (R.symmF u6)); R.transC (R.symm 1 4 u26) u27 u1
  have c4231 : R.eq 2 20 = true → False := fun a0 => let u0 := hm4008; let u1 := hm4044; let u2 := hm4064; let u3 := hm4080; let u4 := hm4090; let u5 := hm4107; let u6 := hm4109; let u7 := of_f (fun u_h => c4220 u_h); let u8 := R.transF1 (R.symm 14 17 u7) u6; let u9 := R.transF1 (R.symm 2 20 a0) u1; let u10 := R.transF1 (R.symm 2 20 a0) u4; let u11 := of_t (fun u_h => c4219 u_h a0); let u12 := of_f (fun u_h => c4214 a0 u_h); let u13 := R.transF2 (R.symm 2 20 a0) (R.symmF u11); let u14 := of_f (fun u_h => c4192 u_h u9 u10); let u15 := R.transF1 u12 u0; let u16 := of_f (fun u_h => c4200 u13 u8 u_h); let u17 := R.transF2 (R.symm 0 12 u14) (R.symmF u15); let u18 := R.trans 0 12 19 u14 u12; let u19 := R.transF2 (R.symm 0 19 u18) (R.symmF u2); let u20 := R.transF1 (R.symm 7 18 u16) u17; c4147 u19 u20 u13
  have c4242 : R.eq 0 17 = true → False := fun a0 => let u0 := hm4012; let u1 := hm4041; let u2 := hm4050; let u3 := hm4064; let u4 := hm4071; let u5 := hm4083; let u6 := hm4107; let u7 := hm4109; let u8 := of_f (fun u_h => c4220 u_h); let u9 := R.transF1 u8 u0; let u10 := R.transF1 (R.symm 14 17 u8) u7; let u11 := of_t (fun u_h => c4231 u_h); let u12 := of_f (fun u_h => c4135 u9 u11 u_h); let u13 := R.transF2 (R.symm 7 20 u12) (R.symmF u1); let u14 := of_f (fun u_h => c4149 u13 u10 u_h); let u15 := R.transF1 (R.symm 12 19 u14) u6; let u16 := R.transF2 (R.symm 0 17 a0) u3; let u17 := R.transF2 (R.symm 0 17 a0) (R.symmF u4); c4198 u17 u16 u15
  exact let u0 := hm4000; let u1 := hm4122; let u2 := hm4126; let u3 := of_t (fun u_h => c4213 u_h); let u4 := of_f (fun u_h => c4220 u_h); let u5 := R.transF1 (R.symm 14 17 u4) u0; let u6 := of_t (fun u_h => c4231 u_h); let u7 := of_t (fun u_h => c4242 u_h); let u8 := of_f (fun u_h => c4195 u7 u_h u5); let u9 := of_f (fun u_h => c4189 u7 u_h u6); R.transC (R.symm 0 19 u8) u9 u3

theorem bad24_17 : ¬ PathGood 2 4 (codeToTourney 7 131084) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 131084 c
  have hm4015 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4062 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4104 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4006 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4081 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4023 : R.eq 16 17 = false := R.symmF (hm2_of hnomono 2 6 1 rfl)
  have hm4134 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4021 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4078 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4026 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4058 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4132 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4042 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4105 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4053 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4133 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4084 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4031 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4091 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4095 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4071 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4121 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4082 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4048 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4094 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4004 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4024 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm3996 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm4011 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4020 : R.eq 2 17 = false := hm2_of hnomono 1 2 6 rfl
  have hm4054 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4092 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4119 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4129 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4043 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm3994 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4112 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4060 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4113 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4009 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4093 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4130 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hr4035 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 4 1 2 0 rfl
  have hr4037 : R.eq 19 7 = false → R.eq 19 0 = false → R.eq 19 3 = false → R.eq 7 0 = false → R.eq 7 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 6 4 1 0 3 rfl
  have hr4049 : R.eq 17 16 = false → R.eq 17 0 = false → R.eq 17 3 = false → R.eq 16 0 = false → R.eq 16 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 2 6 1 0 3 rfl
  have hr4050 : R.eq 5 17 = false → R.eq 5 19 = false → R.eq 5 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 3 2 6 4 1 rfl
  have hr4067 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 3 = false → R.eq 8 1 = false → R.eq 8 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 5 4 2 0 3 rfl
  have hr4074 : R.eq 17 19 = false → R.eq 17 9 = false → R.eq 17 4 = false → R.eq 19 9 = false → R.eq 19 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 2 6 4 3 1 rfl
  have hr4080 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4085 : R.eq 0 3 = false → R.eq 0 5 = false → R.eq 0 17 = false → R.eq 3 5 = false → R.eq 3 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 1 0 3 2 6 rfl
  have hr4088 : R.eq 12 17 = false → R.eq 12 18 = false → R.eq 12 4 = false → R.eq 17 18 = false → R.eq 17 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 5 2 6 3 1 rfl
  have hr4098 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4099 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 2 6 5 4 1 rfl
  have hr4102 : R.eq 14 8 = false → R.eq 14 17 = false → R.eq 14 18 = false → R.eq 8 17 = false → R.eq 8 18 = false → R.eq 17 18 = false → False := hr4_of hnorain 5 4 2 6 3 rfl
  have hr4117 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 3 = false → R.eq 11 0 = false → R.eq 11 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 6 5 1 0 3 rfl
  have hr4118 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 2 6 5 4 0 rfl
  have hr4122 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 3 = false → R.eq 14 6 = false → R.eq 14 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 6 5 4 0 3 rfl
  have hr4131 : R.eq 3 4 = false → R.eq 3 2 = false → R.eq 3 17 = false → R.eq 4 2 = false → R.eq 4 17 = false → R.eq 2 17 = false → False := hr4_of hnorain 0 3 1 2 6 rfl
  have hr4143 : R.eq 9 5 = false → R.eq 9 17 = false → R.eq 9 20 = false → R.eq 5 17 = false → R.eq 5 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 4 3 2 6 5 rfl
  have hr3992 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 3 = false → R.eq 12 1 = false → R.eq 12 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 6 5 2 0 3 rfl
  have hr4010 : R.eq 17 18 = false → R.eq 17 4 = false → R.eq 17 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 6 3 1 0 rfl
  have hr4072 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr4032 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 9 = false → R.eq 17 19 = false → R.eq 17 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 2 6 4 3 rfl
  have c4159 : R.eq 1 7 = false → R.eq 1 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4062; let u2 := hm4104; hr4035 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4161 : R.eq 0 19 = false → R.eq 3 7 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4015; let u2 := hm4081; hr4037 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4168 : R.eq 0 17 = false → R.eq 3 16 = false → R.eq 3 17 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4081; let u2 := hm4134; hr4049 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4169 : R.eq 5 7 = false → R.eq 7 17 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4021; let u2 := hm4078; hr4050 u1 a2 a0 u2 (R.symmF a1) (R.symmF u0)
  have c4179 : R.eq 1 14 = false → R.eq 3 8 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4026; let u1 := hm4058; let u2 := hm4132; hr4067 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4183 : R.eq 4 17 = false → R.eq 4 19 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4042; let u1 := hm4078; let u2 := hm4105; hr4074 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4188 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4053; let u2 := hm4133; hr4080 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4190 : R.eq 0 5 = false → R.eq 0 17 = false → R.eq 3 17 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4081; let u2 := hm4084; hr4085 u1 a0 a1 u2 a2 u0
  have c4193 : R.eq 4 12 = false → R.eq 4 17 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4031; let u1 := hm4091; let u2 := hm4095; hr4088 u2 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u0)
  have c4198 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4053; let u2 := hm4071; hr4098 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4199 : R.eq 7 17 = false → R.eq 7 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4121; let u2 := hm4133; hr4099 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4202 : R.eq 8 18 = false → R.eq 14 17 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4058; let u1 := hm4082; let u2 := hm4091; hr4102 (R.symmF u0) a1 a2 u1 a0 u2
  have c4213 : R.eq 0 20 = false → R.eq 3 11 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4048; let u1 := hm4081; let u2 := hm4094; hr4117 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4214 : R.eq 6 17 = false → R.eq 6 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4004; let u2 := hm4133; hr4118 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4216 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4004; let u2 := hm4024; hr4122 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4223 : R.eq 2 3 = false → R.eq 3 17 = false → R.eq 4 17 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4011; let u2 := hm4020; hr4131 u0 (R.symmF a0) a1 (R.symmF u1) a2 u2
  have c4232 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4071; let u2 := hm4133; hr4143 (R.symmF u1) a1 a2 u0 a0 u2
  have c4237 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4053; let u1 := hm4054; let u2 := hm4084; let u3 := hm4092; let u4 := hm4095; let u5 := hm4105; let u6 := hm4119; let u7 := hm4129; let u8 := hm4132; let u9 := R.transF1 (R.symm 14 17 a0) u0; let u10 := R.transF1 (R.symm 19 20 a1) u3; let u11 := R.transF1 (R.symm 19 20 a1) u5; let u12 := of_f (fun u_h => c4232 u_h u9 u11); let u13 := R.transF1 (R.symm 5 20 u12) u7; let u14 := R.transF1 (R.symm 5 20 u12) u2; let u15 := R.symm 12 3 (r4_4 hr3992 (R.symmF u1) (R.symmF u13) (R.symmF u14) (R.symmF u6) u8); let u16 := R.transF2 (R.symm 3 12 u15) u4; let u17 := R.transF1 a0 u16; c4216 u17 u14 u10
  have c4238 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4006; let u1 := hm4015; let u2 := hm4024; let u3 := hm4042; let u4 := hm4043; let u5 := hm4081; let u6 := hm4092; let u7 := hm4105; let u8 := hm4121; let u9 := hm4133; let u10 := hm4134; let u11 := of_t (fun u_h => c4237 u_h a0); let u12 := R.transF1 (R.symm 19 20 a0) u6; let u13 := R.transF1 (R.symm 19 20 a0) u7; let u14 := of_f (fun u_h => c4188 u_h u11 u13); let u15 := R.transF1 (R.symm 9 17 u14) u3; let u16 := R.transF1 (R.symm 19 20 a0) u1; let u17 := of_f (fun u_h => c4214 u_h u12 u11); let u18 := of_f (fun u_h => c4199 u_h u16 u11); let u19 := R.transF1 (R.symm 6 17 u17) u2; let u20 := of_f (fun u_h => c4223 u_h u19 u15); let u21 := R.transF1 (R.symm 7 17 u18) u0; let u22 := R.transF2 u20 u4; c4168 u21 u22 u19
  have c4239 : R.eq 5 20 = true → R.eq 4 17 = false → False := fun a0 a1 => let u0 := hm3994; let u1 := hm3996; let u2 := hm4031; let u3 := hm4054; let u4 := hm4081; let u5 := hm4084; let u6 := hm4091; let u7 := hm4095; let u8 := hm4112; let u9 := hm4119; let u10 := hm4129; let u11 := hm4132; let u12 := hm4133; let u13 := R.transF1 (R.symm 5 20 a0) u10; let u14 := R.transF1 (R.symm 5 20 a0) u5; let u15 := R.symm 12 3 (r4_4 hr3992 (R.symmF u3) (R.symmF u13) (R.symmF u14) (R.symmF u9) u11); let u16 := R.transF1 (R.symm 3 12 u15) u4; let u17 := R.transF1 (R.symm 3 12 u15) (R.symmF u1); let u18 := R.transF2 (R.symm 3 12 u15) u7; let u19 := of_f (fun u_h => c4223 u_h u18 a1); let u20 := of_f (fun u_h => c4193 u17 a1 u_h); let u21 := R.transF2 u19 u0; let u22 := R.transF1 (R.symm 12 18 u20) u16; let u23 := R.symm 17 0 (r4_2 hr4010 u6 (R.symmF a1) (R.symmF u2) (R.symmF u22) (R.symmF u8)); let u24 := of_f (fun u_h => c4213 u_h u21 u14); R.transC (R.symm 0 17 u23) u24 u12
  have c4240 : R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4031; let u1 := hm4042; let u2 := hm4060; let u3 := hm4062; let u4 := hm4078; let u5 := hm4081; let u6 := hm4082; let u7 := hm4084; let u8 := hm4091; let u9 := hm4112; let u10 := hm4113; let u11 := hm4129; let u12 := hm4132; let u13 := hm4133; let u14 := of_f (fun u_h => c4188 u_h a0 a1); let u15 := R.transF1 (R.symm 9 17 u14) u1; let u16 := of_t (fun u_h => c4239 u_h u15); let u17 := of_f (fun u_h => c4198 u_h u16 a1); let u18 := R.transF1 (R.symm 5 14 u17) u11; let u19 := R.transF1 (R.symm 5 14 u17) u7; let u20 := R.transF2 u17 u2; let u21 := of_f (fun u_h => c4179 u18 u_h u19); let u22 := of_f (fun u_h => c4202 u_h a0 u20); let u23 := R.transF1 (R.symm 3 8 u21) u5; let u24 := R.transF2 (R.symm 3 8 u21) u10; let u25 := R.transF2 (R.symm 3 8 u21) u6; let u26 := R.transF1 (R.symm 8 18 u22) u23; let u27 := of_f (fun u_h => c4223 u_h u25 u15); let u28 := R.symm 17 0 (r4_2 hr4010 u8 (R.symmF u15) (R.symmF u0) (R.symmF u26) (R.symmF u9)); let u29 := R.transF2 u27 u3; let u30 := of_f (fun u_h => c4161 u_h u29 u24); R.transC (R.symm 0 17 u28) u30 u4
  have c4241 : R.eq 9 20 = false → False := fun a0 => let u0 := hm3996; let u1 := hm4006; let u2 := hm4053; let u3 := hm4078; let u4 := hm4112; let u5 := hm4121; let u6 := of_t (fun u_h => c4238 u_h); let u7 := of_f (fun u_h => c4240 u_h a0); let u8 := R.transF1 (R.symm 14 17 u7) u2; let u9 := R.transF1 (R.symm 14 17 u7) u5; let u10 := of_f (fun u_h => c4232 u_h u8 a0); let u11 := of_f (fun u_h => c4239 u10 u_h); let u12 := R.transF1 (R.symm 4 17 u11) u4; let u13 := R.transF1 (R.symm 4 17 u11) u0; let u14 := of_f (fun u_h => c4190 u_h u12 u13); let u15 := R.transF2 (R.symm 5 20 u10) (R.symmF u6); let u16 := R.transF2 u14 u1; c4169 u16 u9 u15
  have c4254 : R.eq 0 5 = true → False := fun a0 => let u0 := hm4009; let u1 := hm4042; let u2 := hm4071; let u3 := hm4093; let u4 := hm4112; let u5 := hm4130; let u6 := of_f (fun u_h => c4241 u_h); let u7 := R.transF1 (R.symm 9 20 u6) u2; let u8 := R.transF1 (R.symm 9 20 u6) u1; let u9 := R.transF2 (R.symm 0 5 a0) u7; let u10 := R.transF2 (R.symm 0 5 a0) u0; hr4072 (R.symmF u5) (R.symmF u8) (R.symmF u9) (R.symmF u3) (R.symmF u10) (R.symmF u4)
  have c4255 : R.eq 4 17 = true → False := fun a0 => let u0 := hm3996; let u1 := hm4112; let u2 := of_t (fun u_h => c4254 u_h); let u3 := R.transF1 (R.symm 4 17 a0) u1; let u4 := R.transF1 (R.symm 4 17 a0) u0; c4190 u2 u3 u4
  exact let u0 := hm3996; let u1 := hm4011; let u2 := hm4054; let u3 := hm4062; let u4 := hm4078; let u5 := hm4081; let u6 := hm4095; let u7 := hm4104; let u8 := hm4105; let u9 := hm4112; let u10 := hm4119; let u11 := hm4132; let u12 := hm4133; let u13 := of_f (fun u_h => c4241 u_h); let u14 := R.transF2 (R.symm 9 20 u13) (R.symmF u12); let u15 := R.transF2 (R.symm 9 20 u13) (R.symmF u2); let u16 := r4_1 hr4032 u6 (R.symmF u15) u4 (R.symmF u14) (R.symmF u8); let u17 := R.transF1 (R.symm 12 19 u16) u10; let u18 := of_t (fun u_h => c4255 u_h); let u19 := of_f (fun u_h => c4183 u18 u_h u14); let u20 := R.transF1 (R.symm 4 19 u19) u9; let u21 := R.transF1 (R.symm 4 19 u19) u0; let u22 := R.transF1 (R.symm 4 19 u19) u1; let u23 := of_f (fun u_h => c4161 u20 u_h u21); let u24 := of_f (fun u_h => c4159 u_h u17 u22); R.transC u24 (R.symm 3 7 u23) u11

theorem bad24_18 : ¬ PathGood 2 4 (codeToTourney 7 131140) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 131140 c
  have hm4011 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4020 : R.eq 2 17 = false := hm2_of hnomono 1 2 6 rfl
  have hm4055 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4024 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4102 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4104 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4058 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4113 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4021 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4090 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4141 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm4016 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4098 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4116 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4082 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4151 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm3996 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4071 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4023 : R.eq 16 17 = false := R.symmF (hm2_of hnomono 2 6 1 rfl)
  have hm4163 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4134 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4150 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4004 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4081 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4033 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4059 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4072 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4123 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4129 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4131 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4137 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4139 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4149 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4154 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm3993 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4040 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4066 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4076 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4115 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4008 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4114 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hr4012 : R.eq 9 4 = false → R.eq 9 2 = false → R.eq 9 17 = false → R.eq 4 2 = false → R.eq 4 17 = false → R.eq 2 17 = false → False := hr4_of hnorain 4 3 1 2 6 rfl
  have hr4036 : R.eq 3 6 = false → R.eq 3 8 = false → R.eq 3 17 = false → R.eq 6 8 = false → R.eq 6 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 3 0 4 2 6 rfl
  have hr4052 : R.eq 17 18 = false → R.eq 17 3 = false → R.eq 17 6 = false → R.eq 18 3 = false → R.eq 18 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 2 6 3 0 4 rfl
  have hr4056 : R.eq 6 9 = false → R.eq 6 5 = false → R.eq 6 17 = false → R.eq 9 5 = false → R.eq 9 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 0 4 3 2 6 rfl
  have hr4068 : R.eq 5 17 = false → R.eq 5 19 = false → R.eq 5 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 3 2 6 4 1 rfl
  have hr4069 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 2 6 4 1 rfl
  have hr4074 : R.eq 6 9 = false → R.eq 6 4 = false → R.eq 6 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 0 4 3 1 2 rfl
  have hr4083 : R.eq 7 2 = false → R.eq 7 17 = false → R.eq 7 20 = false → R.eq 2 17 = false → R.eq 2 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 4 1 2 6 5 rfl
  have hr4103 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4112 : R.eq 5 17 = false → R.eq 5 16 = false → R.eq 5 0 = false → R.eq 17 16 = false → R.eq 17 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 3 2 6 1 0 rfl
  have hr4132 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 6 = false → R.eq 13 3 = false → R.eq 13 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 6 5 3 0 4 rfl
  have hr4133 : R.eq 17 19 = false → R.eq 17 7 = false → R.eq 17 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 2 6 4 1 0 rfl
  have hr4152 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4158 : R.eq 9 5 = false → R.eq 9 17 = false → R.eq 9 20 = false → R.eq 5 17 = false → R.eq 5 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 4 3 2 6 5 rfl
  have hr4018 : R.eq 5 1 = false → R.eq 5 6 = false → R.eq 5 7 = false → R.eq 1 6 = false → R.eq 1 7 = false → R.eq 6 7 = false → False := hr4_of hnorain 3 2 0 4 1 rfl
  have hr4010 : R.eq 17 18 = false → R.eq 17 4 = false → R.eq 17 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 6 3 1 0 rfl
  have hr4037 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 6 = false → R.eq 11 0 = false → R.eq 11 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 6 5 1 0 4 rfl
  have hr4015 : R.eq 12 1 = false → R.eq 12 6 = false → R.eq 12 7 = false → R.eq 1 6 = false → R.eq 1 7 = false → R.eq 6 7 = false → False := hr4_of hnorain 5 2 0 4 1 rfl
  have hr4091 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have c4166 : R.eq 2 9 = false → R.eq 4 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4020; let u2 := hm4055; hr4012 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c4175 : R.eq 3 8 = false → R.eq 3 17 = false → R.eq 6 17 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4102; let u2 := hm4104; hr4036 u0 a0 a1 u1 a2 u2
  have c4182 : R.eq 3 17 = false → R.eq 6 17 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4058; let u2 := hm4113; hr4052 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c4185 : R.eq 5 6 = false → R.eq 6 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4090; let u2 := hm4141; hr4056 u2 (R.symmF a0) a1 (R.symmF u1) a2 u0
  have c4192 : R.eq 5 7 = false → R.eq 7 17 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4021; let u2 := hm4098; hr4068 u1 a2 a0 u2 (R.symmF a1) (R.symmF u0)
  have c4193 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4098; let u2 := hm4116; hr4069 u2 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u0)
  have c4196 : R.eq 2 6 = false → R.eq 4 6 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4055; let u2 := hm4141; hr4074 u2 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c4201 : R.eq 2 20 = false → R.eq 7 17 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4082; let u2 := hm4151; hr4083 (R.symmF u1) a1 a2 u0 a0 u2
  have c4216 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4071; let u2 := hm4151; hr4103 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4224 : R.eq 0 5 = false → R.eq 0 17 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4023; let u2 := hm4163; hr4112 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4235 : R.eq 3 20 = false → R.eq 6 13 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4134; let u2 := hm4150; hr4132 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4236 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 7 17 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4016; let u2 := hm4098; hr4133 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4248 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4071; let u2 := hm4081; hr4152 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4253 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4090; let u2 := hm4151; hr4158 (R.symmF u1) a1 a2 u0 a0 u2
  have c4260 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4016; let u1 := hm4020; let u2 := hm4033; let u3 := hm4055; let u4 := hm4059; let u5 := hm4071; let u6 := hm4072; let u7 := hm4098; let u8 := hm4116; let u9 := hm4123; let u10 := hm4129; let u11 := hm4131; let u12 := hm4137; let u13 := hm4139; let u14 := hm4149; let u15 := hm4151; let u16 := hm4154; let u17 := hm4163; let u18 := R.transF1 (R.symm 14 17 a0) u13; let u19 := R.transF1 (R.symm 19 20 a1) u9; let u20 := R.transF1 (R.symm 14 17 a0) u5; let u21 := of_f (fun u_h => c4253 u_h u20 u19); let u22 := R.transF2 (R.symm 5 20 u21) (R.symmF u6); let u23 := R.transF1 a1 u6; let u24 := R.transF1 (R.symm 19 20 a1) u0; let u25 := of_f (fun u_h => c4193 u_h u18 u23); let u26 := R.transF1 u25 u22; let u27 := of_f (fun u_h => c4201 u_h u18 u24); let u28 := R.transF1 u25 u12; let u29 := R.transF1 (R.symm 2 20 u27) (R.symmF u4); let u30 := R.transF2 (R.symm 2 20 u27) (R.symmF u19); let u31 := r4_1 hr4018 (R.symmF u14) u26 u2 u28 u11; let u32 := R.transF2 (R.symm 5 20 u21) (R.symmF u29); let u33 := of_f (fun u_h => c4166 u30 u_h u20); let u34 := R.transF1 u31 u16; let u35 := of_f (fun u_h => c4224 u34 u_h u32); R.transC u35 (R.symm 4 17 u33) u10
  have c4261 : R.eq 19 20 = true → False := fun a0 => let u0 := hm3993; let u1 := hm4020; let u2 := hm4024; let u3 := hm4040; let u4 := hm4055; let u5 := hm4058; let u6 := hm4066; let u7 := hm4076; let u8 := hm4081; let u9 := hm4102; let u10 := hm4104; let u11 := hm4113; let u12 := hm4115; let u13 := hm4123; let u14 := hm4129; let u15 := hm4141; let u16 := hm4151; let u17 := hm4154; let u18 := of_t (fun u_h => c4260 u_h a0); let u19 := R.transF1 (R.symm 19 20 a0) u13; let u20 := of_f (fun u_h => c4216 u_h u18 u19); let u21 := R.transF1 (R.symm 9 17 u20) u8; let u22 := R.transF1 (R.symm 9 17 u20) u15; let u23 := R.transF1 u20 u1; let u24 := R.transF1 (R.symm 9 17 u20) u4; let u25 := of_f (fun u_h => c4175 u_h u21 u22); let u26 := of_f (fun u_h => c4182 u21 u22 u_h); let u27 := R.transF2 (R.symm 3 8 u25) u7; let u28 := R.transF1 (R.symm 6 18 u26) u17; let u29 := R.transF1 u26 u3; let u30 := of_f (fun u_h => c4248 u27 u_h u19); let u31 := R.symm 17 0 (r4_2 hr4010 u11 (R.symmF u24) (R.symmF u3) (R.symmF u28) (R.symmF u14)); let u32 := of_f (fun u_h => c4196 u_h u29 u23); let u33 := R.transF1 (R.symm 3 20 u30) (R.symmF u2); let u34 := R.transF2 (R.symm 0 17 u31) u16; let u35 := R.transF2 u32 u0; hr4037 (R.symmF u6) (R.symmF u34) (R.symmF u33) (R.symmF u12) (R.symmF u35) u17
  have c4262 : R.eq 9 17 = true → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm3993; let u1 := hm4020; let u2 := hm4024; let u3 := hm4040; let u4 := hm4055; let u5 := hm4058; let u6 := hm4066; let u7 := hm4076; let u8 := hm4081; let u9 := hm4102; let u10 := hm4104; let u11 := hm4113; let u12 := hm4115; let u13 := hm4129; let u14 := hm4141; let u15 := hm4151; let u16 := hm4154; let u17 := R.transF1 (R.symm 9 17 a0) u8; let u18 := R.transF1 (R.symm 9 17 a0) u14; let u19 := R.transF1 a0 u1; let u20 := R.transF1 (R.symm 9 17 a0) u4; let u21 := of_f (fun u_h => c4175 u_h u17 u18); let u22 := of_f (fun u_h => c4182 u17 u18 u_h); let u23 := R.transF2 (R.symm 3 8 u21) u7; let u24 := R.transF1 (R.symm 6 18 u22) u16; let u25 := R.transF1 u22 u3; let u26 := of_f (fun u_h => c4248 u23 u_h a1); let u27 := R.symm 17 0 (r4_2 hr4010 u11 (R.symmF u20) (R.symmF u3) (R.symmF u24) (R.symmF u13)); let u28 := R.transF2 (R.symm 0 17 u27) u15; let u29 := of_f (fun u_h => c4196 u_h u25 u19); let u30 := R.transF1 (R.symm 3 20 u26) (R.symmF u2); let u31 := R.symm 11 6 (r4_4 hr4037 (R.symmF u6) (R.symmF u28) (R.symmF u30) (R.symmF u12) u16); R.transC u29 u31 u0
  have c4263 : R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4033; let u1 := hm4072; let u2 := hm4090; let u3 := hm4098; let u4 := hm4116; let u5 := hm4131; let u6 := hm4137; let u7 := hm4139; let u8 := hm4141; let u9 := hm4149; let u10 := hm4151; let u11 := of_t (fun u_h => c4261 u_h); let u12 := of_f (fun u_h => c4216 a0 u_h a1); let u13 := of_f (fun u_h => c4253 u_h a0 a1); let u14 := R.transF1 (R.symm 14 17 u12) u7; let u15 := R.transF2 (R.symm 5 20 u13) (R.symmF u11); let u16 := R.transF2 (R.symm 5 20 u13) (R.symmF u1); let u17 := of_f (fun u_h => c4192 u_h u14 u15); let u18 := R.transF1 (R.symm 5 7 u17) u9; let u19 := R.transF2 (R.symm 5 7 u17) (R.symmF u5); let u20 := R.transF2 u17 u16; let u21 := R.symm 12 6 (r4_1 hr4015 (R.symmF u6) (R.symmF u20) u0 u18 u5); let u22 := of_f (fun u_h => c4185 u19 u_h a0); R.transC (R.symm 6 12 u21) u22 u4
  have c4264 : R.eq 9 20 = false → False := fun a0 => let u0 := of_t (fun u_h => c4262 u_h a0); c4263 u0 a0
  exact let u0 := hm4008; let u1 := hm4055; let u2 := hm4081; let u3 := hm4090; let u4 := hm4114; let u5 := hm4129; let u6 := hm4131; let u7 := hm4134; let u8 := hm4141; let u9 := hm4150; let u10 := hm4151; let u11 := hm4154; let u12 := of_t (fun u_h => c4261 u_h); let u13 := of_f (fun u_h => c4264 u_h); let u14 := R.transF1 (R.symm 9 20 u13) u2; let u15 := R.transF1 (R.symm 9 20 u13) u8; let u16 := R.transF2 (R.symm 9 20 u13) (R.symmF u10); let u17 := R.transF1 (R.symm 9 20 u13) u1; let u18 := of_f (fun u_h => c4235 u14 u_h u15); let u19 := R.transF1 (R.symm 6 13 u18) u11; let u20 := R.transF1 u18 u0; let u21 := R.symm 20 0 (r4_2 hr4091 (R.symmF u9) (R.symmF u17) (R.symmF u4) (R.symmF u19) (R.symmF u5)); let u22 := of_f (fun u_h => c4185 u20 u_h u16); let u23 := R.transF2 (R.symm 0 20 u21) (R.symmF u12); let u24 := R.transF2 (R.symm 0 20 u21) (R.symmF u10); let u25 := R.transF1 (R.symm 6 17 u22) (R.symmF u6); c4236 u24 u23 u25

theorem bad24_19 : ¬ PathGood 2 4 (codeToTourney 7 132100) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 132100 c
  have hm4010 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4021 : R.eq 2 17 = false := hm2_of hnomono 1 2 6 rfl
  have hm4048 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4073 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4152 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4019 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm4101 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4118 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4121 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4182 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm3992 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4017 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4002 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4004 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4015 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm4016 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4022 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4062 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4064 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4089 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm4091 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4120 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4132 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4171 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4051 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4131 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4153 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm4024 : R.eq 16 17 = false := R.symmF (hm2_of hnomono 2 6 1 rfl)
  have hm4185 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4068 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4109 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4117 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4008 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4029 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm4027 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4139 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4138 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4036 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4050 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4071 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4072 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4094 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm4167 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4119 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4150 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hr4012 : R.eq 9 4 = false → R.eq 9 2 = false → R.eq 9 17 = false → R.eq 4 2 = false → R.eq 4 17 = false → R.eq 2 17 = false → False := hr4_of hnorain 4 3 1 2 6 rfl
  have hr4032 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 17 = false → R.eq 7 2 = false → R.eq 7 17 = false → R.eq 2 17 = false → False := hr4_of hnorain 5 4 1 2 6 rfl
  have hr4129 : R.eq 6 10 = false → R.eq 6 12 = false → R.eq 6 17 = false → R.eq 10 12 = false → R.eq 10 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 4 0 5 2 6 rfl
  have hr4154 : R.eq 10 12 = false → R.eq 10 17 = false → R.eq 10 19 = false → R.eq 12 17 = false → R.eq 12 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 0 5 2 6 4 rfl
  have hr4079 : R.eq 10 11 = false → R.eq 10 2 = false → R.eq 10 17 = false → R.eq 11 2 = false → R.eq 11 17 = false → R.eq 2 17 = false → False := hr4_of hnorain 0 5 1 2 6 rfl
  have hr4123 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 2 6 5 4 1 rfl
  have hr4142 : R.eq 17 19 = false → R.eq 17 7 = false → R.eq 17 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 2 6 4 1 0 rfl
  have hr4175 : R.eq 10 14 = false → R.eq 10 9 = false → R.eq 10 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 0 5 4 3 2 rfl
  have hr4037 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 9 = false → R.eq 17 19 = false → R.eq 17 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 2 6 4 3 rfl
  have hr4180 : R.eq 9 5 = false → R.eq 9 17 = false → R.eq 9 20 = false → R.eq 5 17 = false → R.eq 5 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 4 3 2 6 5 rfl
  have hr4081 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 17 = false → R.eq 9 5 = false → R.eq 9 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 5 4 3 2 6 rfl
  have hr4107 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4112 : R.eq 16 2 = false → R.eq 16 1 = false → R.eq 16 10 = false → R.eq 2 1 = false → R.eq 2 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 6 1 2 0 5 rfl
  have hr4116 : R.eq 5 17 = false → R.eq 5 16 = false → R.eq 5 0 = false → R.eq 17 16 = false → R.eq 17 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 3 2 6 1 0 rfl
  have hr4128 : R.eq 14 8 = false → R.eq 14 17 = false → R.eq 14 18 = false → R.eq 8 17 = false → R.eq 8 18 = false → R.eq 17 18 = false → False := hr4_of hnorain 5 4 2 6 3 rfl
  have hr4161 : R.eq 6 10 = false → R.eq 6 13 = false → R.eq 6 5 = false → R.eq 10 13 = false → R.eq 10 5 = false → R.eq 13 5 = false → False := hr4_of hnorain 4 0 5 3 2 rfl
  have hr4183 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 10 = false → R.eq 8 1 = false → R.eq 8 10 = false → R.eq 1 10 = false → False := hr4_of hnorain 6 4 2 0 5 rfl
  have hr4009 : R.eq 17 18 = false → R.eq 17 4 = false → R.eq 17 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 6 3 1 0 rfl
  have hr4011 : R.eq 17 18 = false → R.eq 17 3 = false → R.eq 17 10 = false → R.eq 18 3 = false → R.eq 18 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 2 6 3 0 5 rfl
  have c4187 : R.eq 2 9 = false → R.eq 4 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4021; let u2 := hm4048; hr4012 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c4195 : R.eq 2 14 = false → R.eq 7 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4073; let u2 := hm4152; hr4032 (R.symmF u2) (R.symmF a0) a2 (R.symmF u1) a1 u0
  have c4210 : R.eq 6 17 = false → R.eq 10 17 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4101; let u2 := hm4118; let u3 := hm4121; let u4 := hm4182; let u5 := r4_1 hr4129 u0 a0 u4 a1 u3; let u6 := R.transF2 u5 u2; hr4154 u4 a1 a2 u3 u6 u1
  have c4227 : R.eq 2 10 = false → R.eq 10 17 = false → R.eq 11 17 = false → False := fun a0 a1 a2 => let u0 := hm3992; let u1 := hm4017; let u2 := hm4021; hr4079 u1 (R.symmF a0) a1 (R.symmF u0) a2 u2
  have c4228 : R.eq 2 20 = false → R.eq 7 17 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4002; let u2 := hm4004; let u3 := hm4015; let u4 := hm4016; let u5 := hm4022; let u6 := hm4062; let u7 := hm4064; let u8 := hm4089; let u9 := hm4091; let u10 := hm4101; let u11 := hm4118; let u12 := hm4120; let u13 := hm4121; let u14 := hm4132; let u15 := hm4152; let u16 := hm4171; let u17 := hm4182; let u18 := R.symm 17 14 (r4_1 hr4123 u16 (R.symmF a1) (R.symmF u0) (R.symmF a2) (R.symmF u15)); let u19 := R.transF1 (R.symm 14 17 u18) u1; let u20 := R.transF1 (R.symm 14 17 u18) u3; let u21 := R.transF1 (R.symm 14 17 u18) u6; let u22 := R.transF1 u18 u5; let u23 := of_f (fun u_h => c4210 u19 u20 u_h); let u24 := R.transF1 (R.symm 10 19 u23) u8; let u25 := R.transF1 u23 u14; let u26 := R.transF1 (R.symm 10 19 u23) (R.symmF u17); let u27 := R.symm 17 0 (r4_2 hr4142 u10 (R.symmF a1) (R.symmF u4) (R.symmF u24) (R.symmF u2)); let u28 := R.symm 10 5 (r4_2 hr4175 u3 (R.symmF u25) (R.symmF u6) (R.symmF u22) (R.symmF u9)); let u29 := R.symm 12 9 (r4_2 hr4037 u13 u26 u10 (R.symmF u21) (R.symmF u14)); let u30 := R.transF1 (R.symm 0 17 u27) (R.symmF u12); let u31 := R.transF2 (R.symm 9 12 u29) u7; let u32 := of_f (fun u_h => c4227 u_h u20 u30); let u33 := r4_4 hr4180 (R.symmF u9) u21 u31 u5 u16; let u34 := R.trans 10 5 20 (R.symm 5 10 u28) u33; R.transC u32 u34 a0
  have c4229 : R.eq 5 14 = false → R.eq 9 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4062; let u2 := hm4091; hr4081 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4248 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4062; let u2 := hm4171; hr4107 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4252 : R.eq 1 16 = false → R.eq 2 10 = false → R.eq 10 16 = false → False := fun a0 a1 a2 => let u0 := hm4051; let u1 := hm4131; let u2 := hm4153; hr4112 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c4256 : R.eq 0 5 = false → R.eq 0 17 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4024; let u2 := hm4185; hr4116 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4258 : R.eq 7 17 = false → R.eq 7 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4152; let u2 := hm4171; hr4123 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4263 : R.eq 8 18 = false → R.eq 14 17 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4068; let u1 := hm4109; let u2 := hm4117; hr4128 (R.symmF u0) a1 a2 u1 a0 u2
  have c4264 : R.eq 6 12 = false → R.eq 6 17 = false → R.eq 10 17 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4121; let u2 := hm4182; hr4129 u0 a0 a1 u2 a2 u1
  have c4273 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 7 17 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4016; let u2 := hm4101; hr4142 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4288 : R.eq 5 6 = false → R.eq 6 13 = false → R.eq 5 10 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4019; let u2 := hm4029; hr4161 u1 a1 (R.symmF a0) u2 (R.symmF a2) (R.symmF u0)
  have c4299 : R.eq 5 10 = false → R.eq 9 10 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4062; let u2 := hm4091; hr4175 u0 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u2)
  have c4304 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4091; let u2 := hm4171; hr4180 (R.symmF u1) a1 a2 u0 a0 u2
  have c4306 : R.eq 1 19 = false → R.eq 8 10 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4139; let u2 := hm4153; hr4183 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4310 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4002; let u1 := hm4015; let u2 := hm4016; let u3 := hm4021; let u4 := hm4048; let u5 := hm4062; let u6 := hm4089; let u7 := hm4101; let u8 := hm4118; let u9 := hm4132; let u10 := hm4138; let u11 := hm4152; let u12 := hm4171; let u13 := R.transF1 (R.symm 14 17 a0) u0; let u14 := R.transF1 (R.symm 14 17 a0) u1; let u15 := R.transF1 (R.symm 14 17 a0) u5; let u16 := R.transF1 (R.symm 19 20 a1) u9; let u17 := R.transF1 (R.symm 19 20 a1) u2; let u18 := of_f (fun u_h => c4210 u13 u14 u_h); let u19 := R.transF1 (R.symm 14 17 a0) u11; let u20 := of_f (fun u_h => c4228 u_h u19 u17); let u21 := R.transF1 (R.symm 10 19 u18) u6; let u22 := R.transF2 (R.symm 2 20 u20) (R.symmF u16); let u23 := of_f (fun u_h => c4273 u_h u21 u19); let u24 := of_f (fun u_h => c4187 u22 u_h u15); R.transC u23 (R.symm 4 17 u24) u10
  have c4311 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4004; let u1 := hm4016; let u2 := hm4021; let u3 := hm4024; let u4 := hm4036; let u5 := hm4048; let u6 := hm4050; let u7 := hm4071; let u8 := hm4072; let u9 := hm4089; let u10 := hm4094; let u11 := hm4117; let u12 := hm4131; let u13 := hm4132; let u14 := hm4138; let u15 := hm4152; let u16 := hm4153; let u17 := hm4167; let u18 := hm4171; let u19 := hm4185; let u20 := of_t (fun u_h => c4310 u_h a0); let u21 := R.transF1 (R.symm 19 20 a0) u13; let u22 := of_f (fun u_h => c4248 u_h u20 u21); let u23 := R.transF1 (R.symm 9 17 u22) u8; let u24 := R.transF1 (R.symm 9 17 u22) u5; let u25 := R.transF1 (R.symm 19 20 a0) u1; let u26 := of_f (fun u_h => c4258 u_h u25 u20); let u27 := R.transF1 (R.symm 7 17 u26) u0; let u28 := R.symm 18 0 (r4_4 hr4009 u11 (R.symmF u24) (R.symmF u27) (R.symmF u4) (R.symmF u14)); let u29 := R.transF1 (R.symm 0 18 u28) (R.symmF u9); let u30 := R.transF2 (R.symm 0 18 u28) (R.symmF u7); let u31 := R.symm 17 10 (r4_2 hr4011 u11 (R.symmF u23) (R.symmF u6) (R.symmF u29) u10); let u32 := of_f (fun u_h => c4256 u30 u27 u_h); let u33 := R.transF1 u31 u2; let u34 := R.transF2 (R.symm 10 17 u31) (R.symmF u3); let u35 := R.transF1 (R.symm 5 16 u32) u17; c4252 u35 u33 u34
  have c4312 : R.eq 0 17 = false → R.eq 9 17 = true → False := fun a0 a1 => let u0 := hm4021; let u1 := hm4024; let u2 := hm4036; let u3 := hm4048; let u4 := hm4050; let u5 := hm4071; let u6 := hm4072; let u7 := hm4089; let u8 := hm4094; let u9 := hm4117; let u10 := hm4131; let u11 := hm4138; let u12 := hm4153; let u13 := hm4167; let u14 := hm4185; let u15 := R.transF1 (R.symm 9 17 a1) u6; let u16 := R.transF1 (R.symm 9 17 a1) u3; let u17 := R.symm 18 0 (r4_4 hr4009 u9 (R.symmF u16) (R.symmF a0) (R.symmF u2) (R.symmF u11)); let u18 := R.transF1 (R.symm 0 18 u17) (R.symmF u7); let u19 := R.transF2 (R.symm 0 18 u17) (R.symmF u5); let u20 := R.symm 17 10 (r4_2 hr4011 u9 (R.symmF u15) (R.symmF u4) (R.symmF u18) u8); let u21 := of_f (fun u_h => c4256 u19 a0 u_h); let u22 := R.transF1 u20 u0; let u23 := R.transF2 (R.symm 10 17 u20) (R.symmF u1); let u24 := R.transF1 (R.symm 5 16 u21) u13; c4252 u24 u22 u23
  have c4313 : R.eq 0 17 = true → R.eq 14 17 = false → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4015; let u2 := hm4073; let u3 := hm4089; let u4 := hm4120; let u5 := hm4152; let u6 := R.transF1 (R.symm 0 17 a0) (R.symmF u3); let u7 := R.transF1 (R.symm 0 17 a0) (R.symmF u0); let u8 := R.transF1 (R.symm 0 17 a0) (R.symmF u4); let u9 := of_f (fun u_h => c4195 u_h u7 a1); let u10 := of_f (fun u_h => c4227 u_h u6 u8); R.transC (R.symm 2 10 u10) u9 u1
  have c4314 : R.eq 14 17 = false → False := fun a0 => let u0 := hm4002; let u1 := hm4015; let u2 := hm4036; let u3 := hm4064; let u4 := hm4071; let u5 := hm4089; let u6 := hm4091; let u7 := hm4101; let u8 := hm4109; let u9 := hm4117; let u10 := hm4118; let u11 := hm4119; let u12 := hm4121; let u13 := hm4132; let u14 := hm4138; let u15 := hm4150; let u16 := hm4171; let u17 := hm4182; let u18 := of_t (fun u_h => c4313 u_h a0); let u19 := of_t (fun u_h => c4312 u18 u_h); let u20 := of_f (fun u_h => c4248 u19 a0 u_h); let u21 := R.transF2 (R.symm 9 20 u20) (R.symmF u3); let u22 := r4_1 hr4037 u12 (R.symmF u21) u7 (R.symmF u19) (R.symmF u13); let u23 := of_f (fun u_h => c4229 u_h u19 a0); let u24 := R.transF1 (R.symm 12 19 u22) u15; let u25 := R.transF1 (R.symm 12 19 u22) u17; let u26 := R.transF2 u23 u4; let u27 := R.transF2 (R.symm 5 14 u23) (R.symmF u0); let u28 := R.transF2 (R.symm 5 14 u23) (R.symmF u1); let u29 := of_f (fun u_h => c4306 u24 u_h u25); let u30 := of_f (fun u_h => c4263 u_h a0 u26); let u31 := of_f (fun u_h => c4288 u27 u_h u28); let u32 := R.transF1 u29 u5; let u33 := R.transF2 u29 u8; let u34 := of_f (fun u_h => c4210 u_h u33 u25); let u35 := R.transF1 (R.symm 8 18 u30) u32; let u36 := R.transF1 u31 u11; let u37 := R.transF1 (R.symm 6 17 u34) u36; hr4009 u9 (R.symmF u37) (R.symmF u18) (R.symmF u2) (R.symmF u35) (R.symmF u14)
  exact let u0 := hm4002; let u1 := hm4015; let u2 := hm4022; let u3 := hm4062; let u4 := hm4064; let u5 := hm4101; let u6 := hm4118; let u7 := hm4121; let u8 := hm4132; let u9 := hm4182; let u10 := of_t (fun u_h => c4311 u_h); let u11 := of_f (fun u_h => c4314 u_h); let u12 := R.transF1 (R.symm 14 17 u11) u0; let u13 := R.transF1 (R.symm 14 17 u11) u1; let u14 := R.transF1 (R.symm 14 17 u11) u3; let u15 := R.transF1 u11 u2; let u16 := of_f (fun u_h => c4264 u_h u12 u13); let u17 := of_f (fun u_h => c4210 u12 u13 u_h); let u18 := R.transF2 u16 u6; let u19 := R.transF2 (R.symm 10 19 u17) u10; let u20 := R.transF1 u17 u8; let u21 := R.symm 12 9 (r4_2 hr4037 u7 u18 u5 (R.symmF u14) (R.symmF u8)); let u22 := of_f (fun u_h => c4299 u_h u20 u15); let u23 := R.transF2 (R.symm 9 12 u21) u4; let u24 := R.transF2 (R.symm 5 10 u22) u19; c4304 u24 u14 u23

theorem bad24_20 : ¬ PathGood 2 4 (codeToTourney 7 131202) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 131202 c
  have hm4009 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4119 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4152 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4034 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4114 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4015 : R.eq 1 17 = false := hm2_of hnomono 0 2 6 rfl
  have hm4048 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4154 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm3999 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4036 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4061 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4042 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4054 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4097 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4115 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4032 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4112 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4004 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm4098 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4067 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm4131 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4024 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4025 : R.eq 16 17 = false := R.symmF (hm2_of hnomono 2 6 1 rfl)
  have hm4166 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4080 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4091 : R.eq 7 9 = false := hm2_of hnomono 1 4 3 rfl
  have hm4142 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm4066 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4026 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4005 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4057 : R.eq 7 16 = false := R.symmF (hm2_of hnomono 6 1 4 rfl)
  have hm4058 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4060 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4092 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4099 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4113 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4116 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4125 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4132 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4043 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4129 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4153 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4124 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4134 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4050 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr4052 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 7 = false → R.eq 13 4 = false → R.eq 13 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 6 5 3 1 4 rfl
  have hr4071 : R.eq 1 17 = false → R.eq 1 20 = false → R.eq 1 11 = false → R.eq 17 20 = false → R.eq 17 11 = false → R.eq 20 11 = false → False := hr4_of hnorain 0 2 6 5 1 rfl
  have hr4075 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr4076 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4082 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 5 1 0 2 rfl
  have hr4095 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4100 : R.eq 17 18 = false → R.eq 17 4 = false → R.eq 17 7 = false → R.eq 18 4 = false → R.eq 18 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 2 6 3 1 4 rfl
  have hr4106 : R.eq 4 7 = false → R.eq 4 8 = false → R.eq 4 17 = false → R.eq 7 8 = false → R.eq 7 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 3 1 4 2 6 rfl
  have hr4108 : R.eq 5 2 = false → R.eq 5 7 = false → R.eq 5 6 = false → R.eq 2 7 = false → R.eq 2 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 3 2 1 4 0 rfl
  have hr4110 : R.eq 5 17 = false → R.eq 5 16 = false → R.eq 5 0 = false → R.eq 17 16 = false → R.eq 17 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 3 2 6 1 0 rfl
  have hr4130 : R.eq 7 9 = false → R.eq 7 5 = false → R.eq 7 17 = false → R.eq 9 5 = false → R.eq 9 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 1 4 3 2 6 rfl
  have hr4139 : R.eq 11 7 = false → R.eq 11 9 = false → R.eq 11 5 = false → R.eq 7 9 = false → R.eq 7 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 5 1 4 3 2 rfl
  have hr4144 : R.eq 11 7 = false → R.eq 11 9 = false → R.eq 11 3 = false → R.eq 7 9 = false → R.eq 7 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 5 1 4 3 0 rfl
  have hr4162 : R.eq 6 1 = false → R.eq 6 17 = false → R.eq 6 20 = false → R.eq 1 17 = false → R.eq 1 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 4 0 2 6 5 rfl
  have hr4164 : R.eq 9 5 = false → R.eq 9 17 = false → R.eq 9 20 = false → R.eq 5 17 = false → R.eq 5 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 4 3 2 6 5 rfl
  have hr4074 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 6 = false → R.eq 17 19 = false → R.eq 17 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 5 2 6 4 0 rfl
  have hr4007 : R.eq 7 9 = false → R.eq 7 3 = false → R.eq 7 1 = false → R.eq 9 3 = false → R.eq 9 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 1 4 3 0 2 rfl
  have hr4006 : R.eq 5 17 = false → R.eq 5 19 = false → R.eq 5 6 = false → R.eq 17 19 = false → R.eq 17 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 3 2 6 4 0 rfl
  have hr4019 : R.eq 12 2 = false → R.eq 12 7 = false → R.eq 12 6 = false → R.eq 2 7 = false → R.eq 2 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 5 2 1 4 0 rfl
  have c4180 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4119; let u2 := hm4152; hr4050 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4182 : R.eq 4 20 = false → R.eq 7 13 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4114; let u2 := hm4152; hr4052 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4192 : R.eq 1 11 = false → R.eq 1 20 = false → R.eq 11 17 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4048; let u2 := hm4154; hr4071 u0 a1 a0 u2 (R.symmF a2) (R.symmF u1)
  have c4195 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4036; let u2 := hm4061; hr4075 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4196 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4042; let u2 := hm4054; hr4076 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4201 : R.eq 0 20 = false → R.eq 1 11 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4048; let u1 := hm4097; let u2 := hm4115; hr4082 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4211 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4054; let u2 := hm4154; hr4095 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4213 : R.eq 4 17 = false → R.eq 7 17 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4034; let u2 := hm4112; hr4100 u2 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u1
  have c4219 : R.eq 4 8 = false → R.eq 4 17 = false → R.eq 7 17 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4034; let u2 := hm4098; hr4106 u1 a0 a1 u0 a2 u2
  have c4221 : R.eq 2 6 = false → R.eq 5 6 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm4067; let u1 := hm4119; let u2 := hm4131; hr4108 (R.symmF u1) a2 a1 u0 a0 (R.symmF u2)
  have c4223 : R.eq 0 5 = false → R.eq 0 17 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4025; let u2 := hm4166; hr4110 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4234 : R.eq 5 7 = false → R.eq 7 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4080; let u2 := hm4091; hr4130 u2 (R.symmF a0) a1 (R.symmF u1) a2 u0
  have c4240 : R.eq 5 7 = false → R.eq 5 11 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm4080; let u1 := hm4091; let u2 := hm4142; hr4139 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c4243 : R.eq 3 7 = false → R.eq 3 11 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm4066; let u1 := hm4091; let u2 := hm4142; hr4144 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u0)
  have c4258 : R.eq 1 20 = false → R.eq 6 17 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4026; let u2 := hm4154; hr4162 (R.symmF u1) a1 a2 u0 a0 u2
  have c4260 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4080; let u2 := hm4154; hr4164 (R.symmF u1) a1 a2 u0 a0 u2
  have c4263 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4005; let u1 := hm4054; let u2 := hm4057; let u3 := hm4058; let u4 := hm4060; let u5 := hm4092; let u6 := hm4097; let u7 := hm4099; let u8 := hm4113; let u9 := hm4116; let u10 := hm4119; let u11 := hm4125; let u12 := hm4131; let u13 := hm4132; let u14 := hm4166; let u15 := R.transF1 (R.symm 14 17 a0) u0; let u16 := R.transF1 (R.symm 14 17 a0) u1; let u17 := R.transF1 (R.symm 19 20 a1) u11; let u18 := of_f (fun u_h => c4260 u_h u16 u17); let u19 := R.transF1 (R.symm 19 20 a1) u8; let u20 := R.transF1 a1 u3; let u21 := R.transF1 (R.symm 19 20 a1) u13; let u22 := R.transF1 (R.symm 5 20 u18) u10; let u23 := R.transF2 (R.symm 5 20 u18) (R.symmF u19); let u24 := of_f (fun u_h => c4258 u_h u15 u19); let u25 := R.symm 12 6 (r4_2 hr4074 u9 u20 u5 (R.symmF u15) (R.symmF u8)); let u26 := of_f (fun u_h => c4195 u_h u22 u21); let u27 := R.transF1 (R.symm 1 20 u24) u6; let u28 := R.transF1 u25 u7; let u29 := R.transF1 (R.symm 2 14 u26) u4; let u30 := R.transF1 u18 u27; let u31 := of_f (fun u_h => c4221 u28 u23 u_h); let u32 := R.transF1 (R.symm 14 17 a0) u29; let u33 := R.transF2 (R.symm 5 7 u31) u2; c4223 u30 u32 u33
  have c4264 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4015; let u1 := hm4034; let u2 := hm4042; let u3 := hm4043; let u4 := hm4061; let u5 := hm4066; let u6 := hm4091; let u7 := hm4097; let u8 := hm4112; let u9 := hm4115; let u10 := hm4125; let u11 := hm4129; let u12 := hm4142; let u13 := hm4153; let u14 := hm4154; let u15 := of_t (fun u_h => c4263 u_h a0); let u16 := R.transF1 (R.symm 19 20 a0) u10; let u17 := of_f (fun u_h => c4211 u_h u15 u16); let u18 := R.transF1 u17 u0; let u19 := R.transF1 (R.symm 9 17 u17) u2; let u20 := R.transF1 (R.symm 9 17 u17) u6; let u21 := of_f (fun u_h => c4219 u_h u19 u20); let u22 := of_f (fun u_h => c4213 u19 u20 u_h); let u23 := R.transF2 (R.symm 4 8 u21) u4; let u24 := R.transF1 u22 u3; let u25 := of_f (fun u_h => c4196 u23 u_h u16); let u26 := R.symm 7 1 (r4_2 hr4007 u6 (R.symmF u24) (R.symmF u5) (R.symmF u18) (R.symmF u13)); let u27 := R.transF1 (R.symm 4 20 u25) u11; let u28 := R.transF1 (R.symm 4 20 u25) (R.symmF u1); let u29 := R.transF2 (R.symm 1 7 u26) u12; let u30 := R.transF2 (R.symm 1 7 u26) u28; c4201 u27 u29 u30
  have c4265 : R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4015; let u1 := hm4034; let u2 := hm4042; let u3 := hm4043; let u4 := hm4061; let u5 := hm4066; let u6 := hm4091; let u7 := hm4097; let u8 := hm4112; let u9 := hm4115; let u10 := hm4129; let u11 := hm4142; let u12 := hm4153; let u13 := hm4154; let u14 := of_f (fun u_h => c4211 u_h a0 a1); let u15 := R.transF1 u14 u0; let u16 := R.transF1 (R.symm 9 17 u14) u2; let u17 := R.transF1 (R.symm 9 17 u14) u6; let u18 := of_f (fun u_h => c4219 u_h u16 u17); let u19 := of_f (fun u_h => c4213 u16 u17 u_h); let u20 := R.transF2 (R.symm 4 8 u18) u4; let u21 := R.transF1 u19 u3; let u22 := of_f (fun u_h => c4196 u20 u_h a1); let u23 := R.symm 7 1 (r4_2 hr4007 u6 (R.symmF u21) (R.symmF u5) (R.symmF u15) (R.symmF u12)); let u24 := R.transF1 (R.symm 4 20 u22) u10; let u25 := R.transF1 (R.symm 4 20 u22) (R.symmF u1); let u26 := R.transF2 (R.symm 1 7 u23) u11; let u27 := R.transF2 (R.symm 1 7 u23) u25; c4201 u24 u26 u27
  have c4266 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4005; let u1 := hm4024; let u2 := hm4054; let u3 := hm4058; let u4 := hm4067; let u5 := hm4092; let u6 := hm4099; let u7 := hm4113; let u8 := hm4116; let u9 := hm4119; let u10 := hm4131; let u11 := of_t (fun u_h => c4264 u_h); let u12 := of_f (fun u_h => c4265 u_h a0); let u13 := R.transF1 (R.symm 14 17 u12) u0; let u14 := R.transF1 (R.symm 14 17 u12) u2; let u15 := of_f (fun u_h => c4260 u_h u14 a0); let u16 := R.transF2 (R.symm 5 20 u15) (R.symmF u11); let u17 := R.transF2 (R.symm 5 20 u15) (R.symmF u3); let u18 := r4_2 hr4006 u1 u16 u5 (R.symmF u13) (R.symmF u7); let u19 := R.transF1 (R.symm 5 6 u18) u9; let u20 := R.transF2 (R.symm 5 6 u18) u10; let u21 := R.transF2 u18 u17; let u22 := R.symm 12 7 (r4_1 hr4019 (R.symmF u6) (R.symmF u21) u4 u19 (R.symmF u10)); let u23 := of_f (fun u_h => c4234 u20 u_h u14); R.transC (R.symm 7 12 u22) u23 u8
  exact let u0 := hm4009; let u1 := hm4024; let u2 := hm4042; let u3 := hm4048; let u4 := hm4067; let u5 := hm4080; let u6 := hm4091; let u7 := hm4114; let u8 := hm4119; let u9 := hm4124; let u10 := hm4134; let u11 := hm4142; let u12 := hm4152; let u13 := hm4153; let u14 := hm4154; let u15 := of_f (fun u_h => c4266 u_h); let u16 := R.transF1 (R.symm 9 20 u15) u2; let u17 := R.transF1 (R.symm 9 20 u15) u6; let u18 := R.transF2 (R.symm 9 20 u15) (R.symmF u3); let u19 := R.transF1 (R.symm 9 20 u15) u5; let u20 := of_f (fun u_h => c4182 u16 u_h u17); let u21 := R.transF1 u20 u10; let u22 := R.transF1 u20 u0; let u23 := R.transF1 (R.symm 7 13 u20) u4; let u24 := of_f (fun u_h => c4243 u21 u_h u18); let u25 := of_f (fun u_h => c4240 u22 u_h u18); let u26 := of_f (fun u_h => c4180 u23 u_h u19); let u27 := R.transF1 (R.symm 3 11 u24) u13; let u28 := R.transF2 u25 u1; let u29 := R.transF1 (R.symm 2 20 u26) u9; c4192 u27 u29 u28

theorem bad24_21 : ¬ PathGood 2 4 (codeToTourney 7 133122) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 133122 c
  have hm4014 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4107 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4154 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm3998 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4049 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4147 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4007 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm4035 : R.eq 16 17 = false := R.symmF (hm2_of hnomono 2 6 1 rfl)
  have hm4136 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4149 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4153 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4020 : R.eq 1 17 = false := hm2_of hnomono 0 2 6 rfl
  have hm4120 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4022 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4101 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4124 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4056 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4146 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4034 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4068 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4091 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4057 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4139 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4173 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4074 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4108 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4186 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4158 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4098 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4005 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4174 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4071 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4045 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4077 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4111 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4017 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4073 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4128 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4012 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4039 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4106 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4121 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4140 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hr4030 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 1 = false → R.eq 7 0 = false → R.eq 7 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 4 1 0 2 rfl
  have hr4053 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 11 = false → R.eq 8 2 = false → R.eq 8 11 = false → R.eq 2 11 = false → False := hr4_of hnorain 6 4 2 1 5 rfl
  have hr4055 : R.eq 17 16 = false → R.eq 17 11 = false → R.eq 17 14 = false → R.eq 16 11 = false → R.eq 16 14 = false → R.eq 11 14 = false → False := hr4_of hnorain 2 6 1 5 4 rfl
  have hr4059 : R.eq 16 11 = false → R.eq 16 13 = false → R.eq 16 3 = false → R.eq 11 13 = false → R.eq 11 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 6 1 5 3 0 rfl
  have hr4061 : R.eq 0 1 = false → R.eq 0 17 = false → R.eq 0 18 = false → R.eq 1 17 = false → R.eq 1 18 = false → R.eq 17 18 = false → False := hr4_of hnorain 1 0 2 6 3 rfl
  have hr4064 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 2 6 4 1 rfl
  have hr4080 : R.eq 9 4 = false → R.eq 9 0 = false → R.eq 9 1 = false → R.eq 4 0 = false → R.eq 4 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 4 3 1 0 2 rfl
  have hr4084 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 17 = false → R.eq 9 5 = false → R.eq 9 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 5 4 3 2 6 rfl
  have hr4113 : R.eq 18 3 = false → R.eq 18 1 = false → R.eq 18 2 = false → R.eq 3 1 = false → R.eq 3 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 6 3 0 2 1 rfl
  have hr4116 : R.eq 11 14 = false → R.eq 11 8 = false → R.eq 11 17 = false → R.eq 14 8 = false → R.eq 14 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 1 5 4 2 6 rfl
  have hr4118 : R.eq 5 17 = false → R.eq 5 16 = false → R.eq 5 0 = false → R.eq 17 16 = false → R.eq 17 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 3 2 6 1 0 rfl
  have hr4119 : R.eq 17 19 = false → R.eq 17 7 = false → R.eq 17 11 = false → R.eq 19 7 = false → R.eq 19 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 2 6 4 1 5 rfl
  have hr4134 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 2 6 5 4 1 rfl
  have hr4086 : R.eq 11 12 = false → R.eq 11 17 = false → R.eq 11 19 = false → R.eq 12 17 = false → R.eq 12 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 1 5 2 6 4 rfl
  have hr4004 : R.eq 19 7 = false → R.eq 19 11 = false → R.eq 19 12 = false → R.eq 7 11 = false → R.eq 7 12 = false → R.eq 11 12 = false → False := hr4_of hnorain 6 4 1 5 2 rfl
  have hr4018 : R.eq 17 18 = false → R.eq 17 4 = false → R.eq 17 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 6 3 1 0 rfl
  have hr4046 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 9 = false → R.eq 17 19 = false → R.eq 17 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 2 6 4 3 rfl
  have hr3997 : R.eq 11 14 = false → R.eq 11 6 = false → R.eq 11 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 1 5 4 0 2 rfl
  have c4193 : R.eq 0 14 = false → R.eq 1 7 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4107; let u2 := hm4154; hr4030 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4203 : R.eq 2 19 = false → R.eq 8 11 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4049; let u2 := hm4147; hr4053 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u0
  have c4205 : R.eq 11 17 = false → R.eq 14 16 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4035; let u2 := hm4136; hr4055 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4207 : R.eq 3 11 = false → R.eq 3 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4149; let u2 := hm4153; hr4059 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u1)
  have c4209 : R.eq 0 17 = false → R.eq 0 18 = false → R.eq 1 18 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4107; let u2 := hm4120; hr4061 u1 a0 a1 u0 a2 u2
  have c4212 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4101; let u2 := hm4124; hr4064 u2 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u0)
  have c4222 : R.eq 0 9 = false → R.eq 1 4 = false → R.eq 1 9 = false → False := fun a0 a1 a2 => let u0 := hm4056; let u1 := hm4107; let u2 := hm4146; hr4080 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4225 : R.eq 5 14 = false → R.eq 9 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4068; let u2 := hm4091; hr4084 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4244 : R.eq 1 18 = false → R.eq 2 3 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4057; let u1 := hm4139; let u2 := hm4173; hr4113 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4247 : R.eq 8 11 = false → R.eq 11 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4074; let u1 := hm4108; let u2 := hm4136; hr4116 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4249 : R.eq 0 5 = false → R.eq 0 17 = false → R.eq 5 16 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4035; let u2 := hm4186; hr4118 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4250 : R.eq 7 17 = false → R.eq 11 17 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4022; let u1 := hm4101; let u2 := hm4158; hr4119 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4251 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 11 17 = false → False := fun a0 a1 a2 => let u0 := hm4098; let u1 := hm4101; let u2 := hm4124; let u3 := hm4158; let u4 := of_f (fun u_h => c4250 a1 a2 u_h); let u5 := R.transF1 (R.symm 11 19 u4) (R.symmF u0); c4212 a0 a1 u5
  have c4260 : R.eq 7 17 = false → R.eq 7 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4154; let u2 := hm4174; hr4134 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4302 : R.eq 11 17 = false → R.eq 12 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4098; let u1 := hm4101; let u2 := hm4124; let u3 := hm4136; let u4 := hm4147; let u5 := r4_2 hr4086 u0 a0 u2 a1 u1; let u6 := of_f (fun u_h => c4247 u_h a0 a2); R.transC u6 u5 u4
  have c4303 : R.eq 12 19 = false → R.eq 14 17 = false → False := fun a0 a1 => let u0 := hm4022; let u1 := hm4071; let u2 := hm4098; let u3 := hm4101; let u4 := hm4154; let u5 := hm4158; let u6 := hm4174; let u7 := of_f (fun u_h => c4302 u_h a0 a1); let u8 := R.transF2 (R.symm 11 17 u7) u3; let u9 := R.transF1 (R.symm 11 17 u7) u5; let u10 := r4_4 hr4004 (R.symmF u0) (R.symmF u8) (R.symmF a0) u5 u2; let u11 := of_f (fun u_h => c4260 u9 u_h a1); R.transC (R.symm 7 12 u10) u11 u1
  have c4304 : R.eq 0 18 = false → R.eq 14 17 = false → False := fun a0 a1 => let u0 := hm4014; let u1 := hm4020; let u2 := hm4045; let u3 := hm4056; let u4 := hm4077; let u5 := hm4091; let u6 := hm4098; let u7 := hm4107; let u8 := hm4108; let u9 := hm4111; let u10 := hm4120; let u11 := hm4136; let u12 := hm4146; let u13 := hm4147; let u14 := hm4154; let u15 := hm4158; let u16 := hm4186; let u17 := of_f (fun u_h => c4303 u_h a1); let u18 := R.transF1 (R.symm 12 19 u17) u6; let u19 := R.transF1 (R.symm 12 19 u17) u9; let u20 := of_f (fun u_h => c4203 u19 u_h u18); let u21 := R.transF2 u20 u8; let u22 := of_f (fun u_h => c4250 u_h u21 u18); let u23 := of_f (fun u_h => c4205 u21 u_h a1); let u24 := R.transF1 (R.symm 7 17 u22) u0; let u25 := R.transF1 u22 u1; let u26 := R.transF1 u23 u16; let u27 := R.symm 17 4 (r4_1 hr4018 u10 (R.symmF u24) (R.symmF u2) (R.symmF a0) (R.symmF u12)); let u28 := of_f (fun u_h => c4209 u24 a0 u_h); let u29 := of_f (fun u_h => c4193 u26 u25 u_h); let u30 := R.transF1 (R.symm 4 17 u27) (R.symmF u3); let u31 := R.transF2 (R.symm 1 18 u28) (R.symmF u4); let u32 := R.transF1 (R.symm 1 14 u29) (R.symmF u31); c4225 u32 u30 a1
  have c4305 : R.eq 14 17 = false → False := fun a0 => let u0 := hm3998; let u1 := hm4017; let u2 := hm4073; let u3 := hm4077; let u4 := hm4107; let u5 := hm4120; let u6 := hm4128; let u7 := hm4139; let u8 := hm4149; let u9 := hm4153; let u10 := hm4173; let u11 := hm4186; let u12 := of_f (fun u_h => c4304 u_h a0); let u13 := R.transF1 (R.symm 0 18 u12) (R.symmF u4); let u14 := R.transF2 (R.symm 0 18 u12) (R.symmF u5); let u15 := R.transF2 (R.symm 0 18 u12) (R.symmF u3); let u16 := R.transF1 (R.symm 0 18 u12) (R.symmF u2); let u17 := of_f (fun u_h => c4244 u13 u_h u16); let u18 := of_f (fun u_h => c4249 u15 u14 u_h); let u19 := R.transF2 u17 u0; let u20 := R.transF2 u17 u6; let u21 := R.transF1 (R.symm 5 16 u18) u20; let u22 := R.transF1 (R.symm 5 16 u18) (R.symmF u1); c4207 u19 u21 u22
  exact let u0 := hm4012; let u1 := hm4014; let u2 := hm4020; let u3 := hm4022; let u4 := hm4039; let u5 := hm4068; let u6 := hm4101; let u7 := hm4106; let u8 := hm4107; let u9 := hm4121; let u10 := hm4124; let u11 := hm4136; let u12 := hm4140; let u13 := hm4146; let u14 := hm4154; let u15 := hm4158; let u16 := of_f (fun u_h => c4305 u_h); let u17 := R.transF1 u16 u2; let u18 := R.transF1 (R.symm 14 17 u16) u5; let u19 := R.transF1 (R.symm 14 17 u16) u14; let u20 := R.transF1 (R.symm 14 17 u16) u11; let u21 := of_f (fun u_h => c4251 u_h u19 u20); let u22 := of_f (fun u_h => c4250 u19 u20 u_h); let u23 := R.transF1 (R.symm 7 12 u21) u1; let u24 := R.transF2 u21 u3; let u25 := R.transF1 u22 u9; let u26 := R.transF1 u22 u12; let u27 := R.symm 12 9 (r4_2 hr4046 u10 u24 u6 (R.symmF u18) (R.symmF u12)); let u28 := R.symm 11 1 (r4_2 hr3997 u11 (R.symmF u25) (R.symmF u0) (R.symmF u17) (R.symmF u4)); let u29 := R.transF1 u27 u23; let u30 := R.transF2 (R.symm 1 11 u28) (R.symmF u7); let u31 := R.transF2 (R.symm 1 11 u28) (R.symmF u26); c4222 u29 u30 u31

theorem bad24_22 : ¬ PathGood 2 4 (codeToTourney 7 133186) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 133186 c
  have hm4040 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4127 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4131 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4071 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4146 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4038 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4112 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4186 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm4027 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4124 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4006 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4163 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4182 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm4005 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4085 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4206 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4121 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4149 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4185 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4177 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4203 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4090 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4134 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4210 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4096 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4205 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4088 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4014 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4035 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm4130 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4153 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4159 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4164 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4173 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4181 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4024 : R.eq 1 17 = false := hm2_of hnomono 0 2 6 rfl
  have hm4052 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4058 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4069 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4171 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4019 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4180 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hr4048 : R.eq 3 6 = false → R.eq 3 8 = false → R.eq 3 17 = false → R.eq 6 8 = false → R.eq 6 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 3 0 4 2 6 rfl
  have hr4066 : R.eq 17 18 = false → R.eq 17 3 = false → R.eq 17 6 = false → R.eq 18 3 = false → R.eq 18 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 2 6 3 0 4 rfl
  have hr4070 : R.eq 6 9 = false → R.eq 6 5 = false → R.eq 6 17 = false → R.eq 9 5 = false → R.eq 9 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 0 4 3 2 6 rfl
  have hr4078 : R.eq 5 17 = false → R.eq 5 19 = false → R.eq 5 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 3 2 6 4 1 rfl
  have hr4086 : R.eq 20 10 = false → R.eq 20 1 = false → R.eq 20 2 = false → R.eq 10 1 = false → R.eq 10 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 6 5 0 2 1 rfl
  have hr4128 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4147 : R.eq 7 11 = false → R.eq 7 12 = false → R.eq 7 17 = false → R.eq 11 12 = false → R.eq 11 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 4 1 5 2 6 rfl
  have hr4170 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 6 = false → R.eq 13 3 = false → R.eq 13 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 6 5 3 0 4 rfl
  have hr4175 : R.eq 12 2 = false → R.eq 12 0 = false → R.eq 12 6 = false → R.eq 2 0 = false → R.eq 2 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 5 2 1 0 4 rfl
  have hr4188 : R.eq 9 3 = false → R.eq 9 1 = false → R.eq 9 2 = false → R.eq 3 1 = false → R.eq 3 2 = false → R.eq 1 2 = false → False := hr4_of hnorain 4 3 0 2 1 rfl
  have hr4213 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr4219 : R.eq 9 5 = false → R.eq 9 17 = false → R.eq 9 20 = false → R.eq 5 17 = false → R.eq 5 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 4 3 2 6 5 rfl
  have hr4021 : R.eq 17 18 = false → R.eq 17 4 = false → R.eq 17 0 = false → R.eq 18 4 = false → R.eq 18 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 2 6 3 1 0 rfl
  have hr4053 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 9 = false → R.eq 17 19 = false → R.eq 17 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 2 6 4 3 rfl
  have hr4022 : R.eq 6 7 = false → R.eq 6 11 = false → R.eq 6 12 = false → R.eq 7 11 = false → R.eq 7 12 = false → R.eq 11 12 = false → False := hr4_of hnorain 0 4 1 5 2 rfl
  have c4240 : R.eq 3 8 = false → R.eq 3 17 = false → R.eq 6 17 = false → False := fun a0 a1 a2 => let u0 := hm4040; let u1 := hm4127; let u2 := hm4131; hr4048 u0 a0 a1 u1 a2 u2
  have c4247 : R.eq 3 17 = false → R.eq 6 17 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4040; let u1 := hm4071; let u2 := hm4146; hr4066 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c4250 : R.eq 5 6 = false → R.eq 6 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4112; let u2 := hm4186; hr4070 u2 (R.symmF a0) a1 (R.symmF u1) a2 u0
  have c4256 : R.eq 5 7 = false → R.eq 7 17 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4038; let u2 := hm4124; hr4078 u1 a2 a0 u2 (R.symmF a1) (R.symmF u0)
  have c4263 : R.eq 1 20 = false → R.eq 2 10 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4163; let u2 := hm4182; hr4086 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4291 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4085; let u2 := hm4206; hr4128 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4305 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 11 17 = false → False := fun a0 a1 a2 => let u0 := hm4121; let u1 := hm4149; let u2 := hm4185; hr4147 u2 a0 a1 u0 a2 u1
  have c4322 : R.eq 3 20 = false → R.eq 6 13 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4040; let u1 := hm4177; let u2 := hm4203; hr4170 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4324 : R.eq 0 12 = false → R.eq 2 6 = false → R.eq 6 12 = false → False := fun a0 a1 a2 => let u0 := hm4090; let u1 := hm4134; let u2 := hm4210; hr4175 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4331 : R.eq 1 9 = false → R.eq 2 3 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm4096; let u1 := hm4163; let u2 := hm4205; hr4188 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4352 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4090; let u2 := hm4134; hr4213 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4358 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4112; let u2 := hm4206; hr4219 (R.symmF u1) a1 a2 u0 a0 u2
  have c4366 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4014; let u1 := hm4035; let u2 := hm4085; let u3 := hm4130; let u4 := hm4149; let u5 := hm4153; let u6 := hm4159; let u7 := hm4163; let u8 := hm4164; let u9 := hm4173; let u10 := hm4181; let u11 := hm4182; let u12 := hm4185; let u13 := hm4210; let u14 := R.transF1 (R.symm 14 17 a0) u10; let u15 := R.transF1 (R.symm 14 17 a0) u6; let u16 := R.transF1 (R.symm 19 20 a1) u8; let u17 := of_f (fun u_h => c4305 u_h u14 u15); let u18 := R.transF1 (R.symm 14 17 a0) u2; let u19 := of_f (fun u_h => c4358 u_h u18 u16); let u20 := R.transF1 (R.symm 7 12 u17) u0; let u21 := R.transF1 (R.symm 7 12 u17) u9; let u22 := R.transF1 (R.symm 5 20 u19) u5; let u23 := of_f (fun u_h => c4324 u20 u_h u21); let u24 := of_f (fun u_h => c4352 u20 u_h u22); let u25 := R.transF2 (R.symm 2 6 u23) u1; let u26 := R.transF1 (R.symm 0 20 u24) (R.symmF u3); c4263 u26 u25 u22
  have c4367 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4024; let u1 := hm4052; let u2 := hm4058; let u3 := hm4069; let u4 := hm4071; let u5 := hm4090; let u6 := hm4096; let u7 := hm4127; let u8 := hm4131; let u9 := hm4146; let u10 := hm4164; let u11 := hm4171; let u12 := hm4186; let u13 := hm4205; let u14 := hm4206; let u15 := hm4210; let u16 := of_t (fun u_h => c4366 u_h a0); let u17 := R.transF1 (R.symm 19 20 a0) u10; let u18 := of_f (fun u_h => c4291 u_h u16 u17); let u19 := R.transF1 u18 u0; let u20 := R.transF1 (R.symm 9 17 u18) u6; let u21 := R.transF1 (R.symm 9 17 u18) u12; let u22 := R.transF1 (R.symm 9 17 u18) u3; let u23 := of_f (fun u_h => c4240 u_h u20 u21); let u24 := of_f (fun u_h => c4247 u20 u21 u_h); let u25 := R.transF1 u23 u2; let u26 := R.transF1 (R.symm 6 18 u24) u15; let u27 := of_f (fun u_h => c4331 u19 u25 u_h); let u28 := R.symm 17 0 (r4_2 hr4021 u9 (R.symmF u22) (R.symmF u1) (R.symmF u26) (R.symmF u11)); let u29 := R.trans 2 9 17 u27 u18; R.transC u28 (R.symm 2 17 u29) u5
  have c4368 : R.eq 9 17 = true → False := fun a0 => let u0 := hm4024; let u1 := hm4052; let u2 := hm4058; let u3 := hm4069; let u4 := hm4071; let u5 := hm4090; let u6 := hm4096; let u7 := hm4127; let u8 := hm4131; let u9 := hm4146; let u10 := hm4171; let u11 := hm4186; let u12 := hm4205; let u13 := hm4210; let u14 := R.transF1 a0 u0; let u15 := R.transF1 (R.symm 9 17 a0) u6; let u16 := R.transF1 (R.symm 9 17 a0) u11; let u17 := R.transF1 (R.symm 9 17 a0) u3; let u18 := of_f (fun u_h => c4240 u_h u15 u16); let u19 := of_f (fun u_h => c4247 u15 u16 u_h); let u20 := R.transF1 u18 u2; let u21 := R.transF1 (R.symm 6 18 u19) u13; let u22 := of_f (fun u_h => c4331 u14 u20 u_h); let u23 := R.symm 17 0 (r4_2 hr4021 u9 (R.symmF u17) (R.symmF u1) (R.symmF u21) (R.symmF u10)); let u24 := R.trans 2 9 17 u22 a0; R.transC u23 (R.symm 2 17 u24) u5
  have c4369 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4088; let u1 := hm4124; let u2 := hm4149; let u3 := hm4159; let u4 := hm4181; let u5 := hm4185; let u6 := hm4206; let u7 := of_t (fun u_h => c4367 u_h); let u8 := of_t (fun u_h => c4368 u_h); let u9 := of_f (fun u_h => c4291 u8 u_h a0); let u10 := of_f (fun u_h => c4358 u_h u8 a0); let u11 := R.transF1 (R.symm 14 17 u9) u4; let u12 := R.transF1 (R.symm 14 17 u9) u3; let u13 := R.transF2 (R.symm 5 20 u10) (R.symmF u7); let u14 := R.transF2 (R.symm 5 20 u10) (R.symmF u0); let u15 := of_f (fun u_h => c4256 u_h u11 u13); let u16 := of_f (fun u_h => c4305 u_h u11 u12); R.transC u15 u16 u14
  exact let u0 := hm4019; let u1 := hm4027; let u2 := hm4088; let u3 := hm4096; let u4 := hm4112; let u5 := hm4121; let u6 := hm4124; let u7 := hm4149; let u8 := hm4164; let u9 := hm4173; let u10 := hm4177; let u11 := hm4180; let u12 := hm4185; let u13 := hm4186; let u14 := hm4203; let u15 := of_t (fun u_h => c4368 u_h); let u16 := of_f (fun u_h => c4369 u_h); let u17 := R.transF1 (R.symm 9 20 u16) u3; let u18 := R.transF1 (R.symm 9 20 u16) u13; let u19 := R.transF2 (R.symm 9 20 u16) (R.symmF u2); let u20 := of_f (fun u_h => c4322 u17 u_h u18); let u21 := r4_1 hr4053 u7 (R.symmF u19) u6 (R.symmF u15) (R.symmF u8); let u22 := R.transF2 (R.symm 6 13 u20) (R.symmF u11); let u23 := R.transF1 u20 u0; let u24 := R.transF1 u21 u1; let u25 := r4_2 hr4022 u9 u22 u12 u24 u5; let u26 := of_f (fun u_h => c4250 u23 u_h u15); R.transC (R.symm 6 12 u25) u26 u7

theorem bad24_23 : ¬ PathGood 2 4 (codeToTourney 7 133189) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 133189 c
  have hm4015 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4032 : R.eq 2 17 = false := hm2_of hnomono 1 2 6 rfl
  have hm4073 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4036 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4131 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4136 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm3995 : R.eq 15 17 = false := R.symmF (hm2_of hnomono 2 6 0 rfl)
  have hm4033 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4204 : R.eq 0 15 = false := R.symmF (hm2_of hnomono 6 0 1 rfl)
  have hm4077 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4153 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4118 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4202 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm4023 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4127 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm3998 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4095 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4113 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4089 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4219 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4125 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4157 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4200 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4185 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4215 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4101 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4045 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4092 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4102 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4115 : R.eq 6 15 = false := R.symmF (hm2_of hnomono 6 0 4 rfl)
  have hm4134 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4156 : R.eq 0 11 = false := hm2_of hnomono 0 1 5 rfl
  have hm4169 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4172 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4173 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4181 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4195 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4197 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4214 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4031 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm4053 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4096 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4135 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4012 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4194 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hr4016 : R.eq 9 4 = false → R.eq 9 2 = false → R.eq 9 17 = false → R.eq 4 2 = false → R.eq 4 17 = false → R.eq 2 17 = false → False := hr4_of hnorain 4 3 1 2 6 rfl
  have hr4049 : R.eq 3 6 = false → R.eq 3 8 = false → R.eq 3 17 = false → R.eq 6 8 = false → R.eq 6 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 3 0 4 2 6 rfl
  have hr4052 : R.eq 5 17 = false → R.eq 5 15 = false → R.eq 5 0 = false → R.eq 17 15 = false → R.eq 17 0 = false → R.eq 15 0 = false → False := hr4_of hnorain 3 2 6 0 1 rfl
  have hr4069 : R.eq 17 18 = false → R.eq 17 3 = false → R.eq 17 6 = false → R.eq 18 3 = false → R.eq 18 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 2 6 3 0 4 rfl
  have hr4074 : R.eq 6 9 = false → R.eq 6 5 = false → R.eq 6 17 = false → R.eq 9 5 = false → R.eq 9 17 = false → R.eq 5 17 = false → False := hr4_of hnorain 0 4 3 2 6 rfl
  have hr4084 : R.eq 5 17 = false → R.eq 5 19 = false → R.eq 5 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 3 2 6 4 1 rfl
  have hr4094 : R.eq 6 9 = false → R.eq 6 4 = false → R.eq 6 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 0 4 3 1 2 rfl
  have hr4110 : R.eq 20 10 = false → R.eq 20 0 = false → R.eq 20 2 = false → R.eq 10 0 = false → R.eq 10 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 6 5 0 1 2 rfl
  have hr4132 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4154 : R.eq 7 11 = false → R.eq 7 12 = false → R.eq 7 17 = false → R.eq 11 12 = false → R.eq 11 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 4 1 5 2 6 rfl
  have hr4107 : R.eq 11 12 = false → R.eq 11 17 = false → R.eq 11 19 = false → R.eq 12 17 = false → R.eq 12 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 1 5 2 6 4 rfl
  have hr4183 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 6 = false → R.eq 13 3 = false → R.eq 13 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 6 5 3 0 4 rfl
  have hr4221 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4228 : R.eq 9 5 = false → R.eq 9 17 = false → R.eq 9 20 = false → R.eq 5 17 = false → R.eq 5 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 4 3 2 6 5 rfl
  have hr4054 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 9 = false → R.eq 17 19 = false → R.eq 17 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 2 6 4 3 rfl
  have hr4030 : R.eq 5 1 = false → R.eq 5 6 = false → R.eq 5 7 = false → R.eq 1 6 = false → R.eq 1 7 = false → R.eq 6 7 = false → False := hr4_of hnorain 3 2 0 4 1 rfl
  have hr4006 : R.eq 9 4 = false → R.eq 9 2 = false → R.eq 9 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 4 3 1 2 0 rfl
  have hr4017 : R.eq 6 7 = false → R.eq 6 11 = false → R.eq 6 12 = false → R.eq 7 11 = false → R.eq 7 12 = false → R.eq 11 12 = false → False := hr4_of hnorain 0 4 1 5 2 rfl
  have c4233 : R.eq 2 9 = false → R.eq 4 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4032; let u2 := hm4073; hr4016 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c4246 : R.eq 3 8 = false → R.eq 3 17 = false → R.eq 6 17 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4131; let u2 := hm4136; hr4049 u0 a0 a1 u1 a2 u2
  have c4247 : R.eq 0 5 = false → R.eq 0 17 = false → R.eq 5 15 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4033; let u2 := hm4204; hr4052 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4257 : R.eq 3 17 = false → R.eq 6 17 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4077; let u2 := hm4153; hr4069 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c4260 : R.eq 5 6 = false → R.eq 6 17 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4118; let u2 := hm4202; hr4074 u2 (R.symmF a0) a1 (R.symmF u1) a2 u0
  have c4266 : R.eq 5 7 = false → R.eq 7 17 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4033; let u2 := hm4127; hr4084 u1 a2 a0 u2 (R.symmF a1) (R.symmF u0)
  have c4272 : R.eq 2 6 = false → R.eq 4 6 = false → R.eq 2 9 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4073; let u2 := hm4202; hr4094 u2 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c4281 : R.eq 0 20 = false → R.eq 2 10 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4095; let u2 := hm4113; hr4110 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4295 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4089; let u2 := hm4219; hr4132 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4311 : R.eq 7 17 = false → R.eq 11 17 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4125; let u2 := hm4127; let u3 := hm4157; let u4 := hm4200; let u5 := r4_1 hr4154 u4 a0 u1 a1 u3; let u6 := R.transF2 u5 u0; hr4107 u1 a1 a2 u3 u6 u2
  have c4312 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 11 17 = false → False := fun a0 a1 a2 => let u0 := hm4125; let u1 := hm4157; let u2 := hm4200; hr4154 u2 a0 a1 u0 a2 u1
  have c4333 : R.eq 3 20 = false → R.eq 6 13 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4185; let u2 := hm4215; hr4183 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4361 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4089; let u2 := hm4101; hr4221 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4368 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4118; let u2 := hm4219; hr4228 (R.symmF u1) a1 a2 u0 a0 u2
  have c4372 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4015; let u1 := hm4023; let u2 := hm4032; let u3 := hm4045; let u4 := hm4073; let u5 := hm4089; let u6 := hm4092; let u7 := hm4102; let u8 := hm4115; let u9 := hm4127; let u10 := hm4134; let u11 := hm4156; let u12 := hm4157; let u13 := hm4169; let u14 := hm4172; let u15 := hm4173; let u16 := hm4181; let u17 := hm4195; let u18 := hm4197; let u19 := hm4200; let u20 := hm4204; let u21 := hm4214; let u22 := R.transF1 (R.symm 14 17 a0) u18; let u23 := R.transF1 (R.symm 14 17 a0) u13; let u24 := R.transF1 (R.symm 19 20 a1) u15; let u25 := of_f (fun u_h => c4312 u_h u22 u23); let u26 := R.transF2 u25 u1; let u27 := R.transF1 (R.symm 14 17 a0) u5; let u28 := of_f (fun u_h => c4368 u_h u27 u24); let u29 := R.symm 12 9 (r4_2 hr4054 u12 u26 u9 (R.symmF u27) (R.symmF u15)); let u30 := R.transF2 (R.symm 5 20 u28) (R.symmF u6); let u31 := R.transF1 u25 u30; let u32 := of_f (fun u_h => c4266 u31 u22 u_h); let u33 := of_f (fun u_h => c4311 u22 u23 u_h); let u34 := R.transF1 u25 u17; let u35 := R.transF1 (R.symm 7 12 u25) u7; let u36 := R.transF1 u29 u17; let u37 := R.transF1 u29 u35; let u38 := R.transF1 (R.symm 11 19 u33) u11; let u39 := r4_1 hr4030 (R.symmF u21) u31 u3 u34 u16; let u40 := R.symm 4 1 (r4_4 hr4006 (R.symmF u4) (R.symmF u37) (R.symmF u36) (R.symmF u0) (R.symmF u14)); let u41 := of_f (fun u_h => c4233 u37 u_h u27); let u42 := R.transF1 u32 u38; let u43 := R.transF2 (R.symm 5 6 u39) u8; let u44 := R.transF1 (R.symm 1 4 u40) u10; let u45 := R.transF1 (R.symm 4 17 u41) u44; c4247 u42 u45 u43
  have c4373 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4031; let u1 := hm4032; let u2 := hm4036; let u3 := hm4053; let u4 := hm4077; let u5 := hm4096; let u6 := hm4101; let u7 := hm4113; let u8 := hm4131; let u9 := hm4135; let u10 := hm4136; let u11 := hm4153; let u12 := hm4173; let u13 := hm4202; let u14 := hm4219; let u15 := of_t (fun u_h => c4372 u_h a0); let u16 := R.transF1 (R.symm 19 20 a0) u12; let u17 := of_f (fun u_h => c4295 u_h u15 u16); let u18 := R.transF1 (R.symm 9 17 u17) u6; let u19 := R.transF1 (R.symm 9 17 u17) u13; let u20 := R.transF1 u17 u1; let u21 := of_f (fun u_h => c4246 u_h u18 u19); let u22 := of_f (fun u_h => c4257 u18 u19 u_h); let u23 := R.transF2 (R.symm 3 8 u21) u5; let u24 := R.transF1 u22 u3; let u25 := of_f (fun u_h => c4361 u23 u_h u16); let u26 := of_f (fun u_h => c4272 u_h u24 u20); let u27 := R.transF1 (R.symm 3 20 u25) u9; let u28 := R.transF1 (R.symm 3 20 u25) (R.symmF u2); let u29 := R.transF2 (R.symm 2 6 u26) u0; let u30 := R.transF2 (R.symm 2 6 u26) u28; c4281 u27 u29 u30
  have c4374 : R.eq 9 17 = true → False := fun a0 => let u0 := hm4031; let u1 := hm4032; let u2 := hm4036; let u3 := hm4053; let u4 := hm4077; let u5 := hm4096; let u6 := hm4101; let u7 := hm4113; let u8 := hm4131; let u9 := hm4135; let u10 := hm4136; let u11 := hm4153; let u12 := hm4202; let u13 := hm4219; let u14 := R.transF2 (R.symm 9 17 a0) u13; let u15 := R.transF1 (R.symm 9 17 a0) u6; let u16 := R.transF1 (R.symm 9 17 a0) u12; let u17 := R.transF1 a0 u1; let u18 := of_f (fun u_h => c4246 u_h u15 u16); let u19 := of_f (fun u_h => c4257 u15 u16 u_h); let u20 := R.transF2 (R.symm 3 8 u18) u5; let u21 := R.transF1 u19 u3; let u22 := of_f (fun u_h => c4361 u20 u_h u14); let u23 := of_f (fun u_h => c4272 u_h u21 u17); let u24 := R.transF1 (R.symm 3 20 u22) u9; let u25 := R.transF1 (R.symm 3 20 u22) (R.symmF u2); let u26 := R.transF2 (R.symm 2 6 u23) u0; let u27 := R.transF2 (R.symm 2 6 u23) u25; c4281 u24 u26 u27
  have c4375 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4092; let u1 := hm4127; let u2 := hm4157; let u3 := hm4169; let u4 := hm4197; let u5 := hm4200; let u6 := hm4219; let u7 := of_t (fun u_h => c4373 u_h); let u8 := of_t (fun u_h => c4374 u_h); let u9 := of_f (fun u_h => c4295 u8 u_h a0); let u10 := of_f (fun u_h => c4368 u_h u8 a0); let u11 := R.transF1 (R.symm 14 17 u9) u4; let u12 := R.transF1 (R.symm 14 17 u9) u3; let u13 := R.transF2 (R.symm 5 20 u10) (R.symmF u7); let u14 := R.transF2 (R.symm 5 20 u10) (R.symmF u0); let u15 := of_f (fun u_h => c4266 u_h u11 u13); let u16 := of_f (fun u_h => c4312 u_h u11 u12); R.transC u15 u16 u14
  exact let u0 := hm4012; let u1 := hm4023; let u2 := hm4092; let u3 := hm4101; let u4 := hm4118; let u5 := hm4125; let u6 := hm4127; let u7 := hm4157; let u8 := hm4173; let u9 := hm4181; let u10 := hm4185; let u11 := hm4194; let u12 := hm4200; let u13 := hm4202; let u14 := hm4215; let u15 := of_t (fun u_h => c4374 u_h); let u16 := of_f (fun u_h => c4375 u_h); let u17 := R.transF1 (R.symm 9 20 u16) u3; let u18 := R.transF1 (R.symm 9 20 u16) u13; let u19 := R.transF2 (R.symm 9 20 u16) (R.symmF u2); let u20 := of_f (fun u_h => c4333 u17 u_h u18); let u21 := r4_1 hr4054 u7 (R.symmF u19) u6 (R.symmF u15) (R.symmF u8); let u22 := R.transF2 (R.symm 6 13 u20) (R.symmF u11); let u23 := R.transF1 u20 u0; let u24 := R.transF1 u21 u1; let u25 := r4_2 hr4017 u9 u22 u12 u24 u5; let u26 := of_f (fun u_h => c4260 u23 u_h u15); R.transC (R.symm 6 12 u25) u26 u7

theorem bad24_24 : ¬ PathGood 2 4 (codeToTourney 7 73729) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 73729 c
  have hm3995 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4000 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4139 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4053 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4148 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4081 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4106 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4016 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4038 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4041 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4042 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4057 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4066 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4067 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4068 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4075 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4090 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4091 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4092 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4098 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4119 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4131 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4150 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4153 : R.eq 0 16 = false := hm2_of hnomono 0 1 6 rfl
  have hm4023 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4113 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4043 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4024 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4077 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm3997 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4032 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4062 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4103 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4110 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4118 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm3996 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4046 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4087 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hr4030 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 5 4 0 1 rfl
  have hr4044 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 1 6 5 4 3 rfl
  have hr4069 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 4 3 2 1 rfl
  have hr4014 : R.eq 9 4 = false → R.eq 9 16 = false → R.eq 9 20 = false → R.eq 4 16 = false → R.eq 4 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 4 3 1 6 5 rfl
  have hr4145 : R.eq 16 18 = false → R.eq 16 13 = false → R.eq 16 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 1 6 3 5 4 rfl
  have hr4134 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr4138 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4104 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4117 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4122 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr4127 : R.eq 4 16 = false → R.eq 4 19 = false → R.eq 4 8 = false → R.eq 16 19 = false → R.eq 16 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 3 1 6 4 2 rfl
  have hr4128 : R.eq 9 13 = false → R.eq 9 10 = false → R.eq 9 0 = false → R.eq 13 10 = false → R.eq 13 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 4 3 5 0 1 rfl
  have hr4151 : R.eq 11 16 = false → R.eq 11 19 = false → R.eq 11 8 = false → R.eq 16 19 = false → R.eq 16 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 1 6 4 2 rfl
  have hr3992 : R.eq 9 13 = false → R.eq 9 11 = false → R.eq 9 16 = false → R.eq 13 11 = false → R.eq 13 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 4 3 5 1 6 rfl
  have hr4076 : R.eq 9 5 = false → R.eq 9 1 = false → R.eq 9 0 = false → R.eq 5 1 = false → R.eq 5 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 4 3 2 0 1 rfl
  have hr4025 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 12 = false → R.eq 9 13 = false → R.eq 9 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 6 4 3 5 2 rfl
  have hr4059 : R.eq 9 13 = false → R.eq 9 12 = false → R.eq 9 2 = false → R.eq 13 12 = false → R.eq 13 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 4 3 5 2 1 rfl
  have c4160 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4000; let u2 := hm4139; hr4030 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4166 : R.eq 9 16 = false → R.eq 14 16 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4053; let u2 := hm4148; hr4044 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4179 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4081; let u2 := hm4106; hr4069 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4184 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun _ a1 a2 => let u0 := hm3995; let u1 := hm4016; let u2 := hm4038; let u3 := hm4041; let u4 := hm4042; let u5 := hm4053; let u6 := hm4057; let u7 := hm4066; let u8 := hm4067; let u9 := hm4068; let u10 := hm4075; let u11 := hm4081; let u12 := hm4090; let u13 := hm4091; let u14 := hm4092; let u15 := hm4098; let u16 := hm4106; let u17 := hm4119; let u18 := hm4131; let u19 := hm4148; let u20 := hm4150; let u21 := hm4153; let u22 := r4_1 hr4014 (R.symmF u2) a2 u1 a1 u19; let u23 := R.transF1 u22 u21; let u24 := R.transF1 (R.symm 9 16 u22) (R.symmF u5); let u25 := R.transF1 u22 u4; let u26 := R.transF1 (R.symm 9 16 u22) (R.symmF u10); let u27 := R.symm 18 14 (r4_4 hr4145 u9 (R.symmF u26) (R.symmF u24) (R.symmF u15) u20); let u28 := R.transF1 u27 u3; let u29 := R.transF1 u27 u7; let u30 := R.symm 14 0 (r4_2 hr4134 (R.symmF u5) (R.symmF u28) (R.symmF u8) (R.symmF u23) (R.symmF u13)); let u31 := R.symm 20 3 (r4_2 hr4138 (R.symmF u0) (R.symmF a2) (R.symmF u5) (R.symmF u28) (R.symmF u8)); let u32 := R.symm 20 5 (r4_2 hr4104 (R.symmF u0) (R.symmF a2) (R.symmF u5) (R.symmF u29) (R.symmF u11)); let u33 := of_f (fun u_h => c4179 u25 u_h u29); let u34 := R.transF1 (R.symm 3 20 u31) u13; let u35 := R.transF1 (R.symm 5 20 u32) u18; let u36 := R.trans 0 14 2 u30 (R.symm 2 14 u33); let u37 := R.symm 12 0 (r4_4 hr4117 (R.symmF u6) (R.symmF u35) (R.symmF u34) (R.symmF u17) (R.symmF u12)); R.transC (R.symm 0 2 u36) u37 u14
  have c4203 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4053; let u2 := hm4081; hr4104 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4213 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4057; let u1 := hm4090; let u2 := hm4119; hr4117 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4215 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4090; let u2 := hm4113; hr4122 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4219 : R.eq 4 8 = false → R.eq 4 19 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4043; let u2 := hm4113; hr4127 u0 a1 a0 u1 (R.symmF a2) (R.symmF u2)
  have c4220 : R.eq 0 9 = false → R.eq 0 13 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4075; let u2 := hm4077; hr4128 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4225 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4067; let u2 := hm4091; hr4134 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4229 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4053; let u2 := hm4067; hr4138 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4235 : R.eq 13 16 = false → R.eq 14 16 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4068; let u1 := hm4098; let u2 := hm4150; hr4145 u0 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u2
  have c4239 : R.eq 8 11 = false → R.eq 11 19 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4043; let u2 := hm4113; hr4151 u0 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u2)
  have c4243 : R.eq 14 16 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4023; let u2 := hm4032; let u3 := hm4042; let u4 := hm4053; let u5 := hm4062; let u6 := hm4075; let u7 := hm4081; let u8 := hm4090; let u9 := hm4103; let u10 := hm4106; let u11 := hm4110; let u12 := hm4113; let u13 := hm4118; let u14 := hm4131; let u15 := hm4139; let u16 := hm4150; let u17 := hm4153; let u18 := R.transF1 (R.symm 14 16 a0) u5; let u19 := R.transF1 (R.symm 14 16 a0) u16; let u20 := R.transF1 (R.symm 14 16 a0) u4; let u21 := r4_1 hr3992 u6 u20 (R.symmF u13) u19 u0; let u22 := R.transF2 u21 u11; let u23 := of_f (fun u_h => c4239 u_h u22 u18); let u24 := R.transF1 a0 u17; let u25 := R.transF1 a0 u3; let u26 := R.transF1 (R.symm 19 20 a1) u9; let u27 := R.transF1 (R.symm 19 20 a1) u12; let u28 := R.transF1 (R.symm 8 11 u23) u1; let u29 := R.transF1 (R.symm 8 11 u23) u2; let u30 := R.trans 8 11 9 u23 (R.symm 9 11 u21); let u31 := of_f (fun u_h => c4160 u24 u_h u26); let u32 := R.transF2 (R.symm 0 20 u31) (R.symmF u27); let u33 := R.transF1 u21 u28; let u34 := R.transF1 u21 u29; let u35 := of_f (fun u_h => c4179 u34 u25 u_h); let u36 := R.transF1 (R.symm 8 9 u30) u32; let u37 := R.symm 5 0 (r4_4 hr4076 (R.symmF u7) (R.symmF u33) (R.symmF u36) (R.symmF u14) (R.symmF u8)); R.transC u37 u35 u24
  have c4244 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4041; let u1 := hm4042; let u2 := hm4053; let u3 := hm4066; let u4 := hm4075; let u5 := hm4081; let u6 := hm4091; let u7 := hm4092; let u8 := hm4106; let u9 := hm4110; let u10 := hm4119; let u11 := hm4131; let u12 := hm4148; let u13 := hm4150; let u14 := hm4153; let u15 := of_t (fun u_h => c4243 u_h a0); let u16 := R.transF1 (R.symm 19 20 a0) u9; let u17 := of_f (fun u_h => c4166 u_h u15 u16); let u18 := R.transF1 u17 u14; let u19 := R.transF1 u17 u1; let u20 := R.transF1 (R.symm 9 16 u17) (R.symmF u4); let u21 := of_f (fun u_h => c4235 u20 u15 u_h); let u22 := R.transF1 u21 u0; let u23 := R.transF1 u21 u3; let u24 := of_f (fun u_h => c4229 u22 u_h u16); let u25 := of_f (fun u_h => c4225 u18 u_h u22); let u26 := of_f (fun u_h => c4203 u23 u_h u16); let u27 := of_f (fun u_h => c4179 u19 u_h u23); let u28 := R.transF1 (R.symm 3 20 u24) u6; let u29 := R.transF1 (R.symm 5 20 u26) u11; let u30 := R.trans 0 14 2 u25 (R.symm 2 14 u27); let u31 := of_f (fun u_h => c4213 u_h u28 u29); R.transC (R.symm 0 2 u30) u31 u7
  have c4245 : R.eq 14 16 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4041; let u1 := hm4042; let u2 := hm4053; let u3 := hm4066; let u4 := hm4075; let u5 := hm4081; let u6 := hm4091; let u7 := hm4092; let u8 := hm4106; let u9 := hm4119; let u10 := hm4131; let u11 := hm4148; let u12 := hm4150; let u13 := hm4153; let u14 := of_f (fun u_h => c4166 u_h a0 a1); let u15 := R.transF1 u14 u13; let u16 := R.transF1 u14 u1; let u17 := R.transF1 (R.symm 9 16 u14) (R.symmF u4); let u18 := of_f (fun u_h => c4235 u17 a0 u_h); let u19 := R.transF1 u18 u0; let u20 := R.transF1 u18 u3; let u21 := of_f (fun u_h => c4229 u19 u_h a1); let u22 := of_f (fun u_h => c4225 u15 u_h u19); let u23 := of_f (fun u_h => c4203 u20 u_h a1); let u24 := of_f (fun u_h => c4179 u16 u_h u20); let u25 := R.transF1 (R.symm 3 20 u21) u6; let u26 := R.transF1 (R.symm 5 20 u23) u10; let u27 := R.trans 0 14 2 u22 (R.symm 2 14 u24); let u28 := of_f (fun u_h => c4213 u_h u25 u26); R.transC (R.symm 0 2 u27) u28 u7
  have c4246 : R.eq 9 20 = false → False := fun a0 => let u0 := hm3997; let u1 := hm4016; let u2 := hm4038; let u3 := hm4053; let u4 := hm4062; let u5 := hm4075; let u6 := hm4110; let u7 := hm4118; let u8 := hm4150; let u9 := of_t (fun u_h => c4244 u_h); let u10 := of_f (fun u_h => c4245 u_h a0); let u11 := R.transF1 u10 u1; let u12 := R.transF1 (R.symm 14 16 u10) u4; let u13 := R.transF1 (R.symm 14 16 u10) u8; let u14 := R.transF1 (R.symm 14 16 u10) u3; let u15 := r4_1 hr3992 u5 u14 (R.symmF u7) u13 u0; let u16 := of_f (fun u_h => c4184 u11 u_h a0); let u17 := R.transF2 u15 u6; let u18 := R.transF1 (R.symm 9 11 u15) u2; let u19 := R.transF2 (R.symm 4 20 u16) (R.symmF u9); let u20 := of_f (fun u_h => c4239 u_h u17 u12); let u21 := of_f (fun u_h => c4219 u_h u19 u12); R.transC u21 u20 u18
  exact let u0 := hm3996; let u1 := hm3997; let u2 := hm4032; let u3 := hm4042; let u4 := hm4043; let u5 := hm4046; let u6 := hm4057; let u7 := hm4075; let u8 := hm4087; let u9 := hm4092; let u10 := hm4110; let u11 := hm4118; let u12 := hm4119; let u13 := hm4148; let u14 := hm4153; let u15 := of_f (fun u_h => c4246 u_h); let u16 := R.transF2 (R.symm 9 20 u15) (R.symmF u0); let u17 := R.transF2 (R.symm 9 20 u15) (R.symmF u6); let u18 := R.transF2 (R.symm 9 20 u15) (R.symmF u13); let u19 := R.transF2 (R.symm 9 20 u15) (R.symmF u5); let u20 := r4_4 hr3992 u7 u19 u18 (R.symmF u11) u1; let u21 := R.transF1 u20 u14; let u22 := R.transF2 (R.symm 13 16 u20) u4; let u23 := R.transF1 u20 u3; let u24 := of_f (fun u_h => c4220 u_h u21 u16); let u25 := R.symm 19 12 (r4_2 hr4025 (R.symmF u10) (R.symmF u22) u7 u17 (R.symmF u8)); let u26 := R.symm 9 2 (r4_2 hr4059 u7 u17 (R.symmF u8) (R.symmF u23) (R.symmF u9)); let u27 := R.transF2 (R.symm 0 9 u24) u10; let u28 := R.transF1 (R.symm 12 19 u25) u12; let u29 := R.trans 0 9 2 u24 (R.symm 2 9 u26); let u30 := of_f (fun u_h => c4215 u_h u27 u28); R.transC (R.symm 0 2 u29) u30 u2

theorem bad24_25 : ¬ PathGood 2 4 (codeToTourney 7 40996) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 40996 c
  have hm4021 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4036 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4050 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4020 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4082 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4137 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4123 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4187 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4032 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4097 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4138 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4062 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4075 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4141 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4000 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4103 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm3995 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4150 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm4047 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4078 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4118 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4004 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4102 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4070 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4133 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4112 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4151 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4043 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4038 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4110 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm4081 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4006 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4016 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4100 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4142 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4153 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4161 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4014 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4067 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4130 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4001 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4076 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hr4035 : R.eq 8 1 = false → R.eq 8 15 = false → R.eq 8 18 = false → R.eq 1 15 = false → R.eq 1 18 = false → R.eq 15 18 = false → False := hr4_of hnorain 4 2 0 6 3 rfl
  have hr4053 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 4 1 2 0 rfl
  have hr4059 : R.eq 15 18 = false → R.eq 15 13 = false → R.eq 15 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 0 6 3 5 4 rfl
  have hr4063 : R.eq 15 19 = false → R.eq 15 9 = false → R.eq 15 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 0 6 4 3 5 rfl
  have hr4069 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr4071 : R.eq 15 20 = false → R.eq 15 14 = false → R.eq 15 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 0 6 5 4 3 rfl
  have hr4080 : R.eq 18 13 = false → R.eq 18 11 = false → R.eq 18 2 = false → R.eq 13 11 = false → R.eq 13 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 6 3 5 1 2 rfl
  have hr4085 : R.eq 14 8 = false → R.eq 14 5 = false → R.eq 14 3 = false → R.eq 8 5 = false → R.eq 8 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 5 4 2 3 0 rfl
  have hr4090 : R.eq 13 14 = false → R.eq 13 6 = false → R.eq 13 15 = false → R.eq 14 6 = false → R.eq 14 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 3 5 4 0 6 rfl
  have hr4094 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4104 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 5 = false → R.eq 11 2 = false → R.eq 11 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 6 5 1 2 3 rfl
  have hr4109 : R.eq 9 13 = false → R.eq 9 12 = false → R.eq 9 1 = false → R.eq 13 12 = false → R.eq 13 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 4 3 5 2 0 rfl
  have hr4119 : R.eq 6 15 = false → R.eq 6 18 = false → R.eq 6 4 = false → R.eq 15 18 = false → R.eq 15 4 = false → R.eq 18 4 = false → False := hr4_of hnorain 4 0 6 3 1 rfl
  have hr4184 : R.eq 10 15 = false → R.eq 10 19 = false → R.eq 10 9 = false → R.eq 15 19 = false → R.eq 15 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 0 6 4 3 rfl
  have hr4135 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 11 = false → R.eq 9 13 = false → R.eq 9 11 = false → R.eq 13 11 = false → False := hr4_of hnorain 6 4 3 5 1 rfl
  have hr4172 : R.eq 10 15 = false → R.eq 10 19 = false → R.eq 10 7 = false → R.eq 15 19 = false → R.eq 15 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 0 6 4 1 rfl
  have hr4179 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4025 : R.eq 10 15 = false → R.eq 10 19 = false → R.eq 10 8 = false → R.eq 15 19 = false → R.eq 15 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 0 6 4 2 rfl
  have hr4072 : R.eq 13 11 = false → R.eq 13 0 = false → R.eq 13 15 = false → R.eq 11 0 = false → R.eq 11 15 = false → R.eq 0 15 = false → False := hr4_of hnorain 3 5 1 0 6 rfl
  have hr4012 : R.eq 3 15 = false → R.eq 3 19 = false → R.eq 3 8 = false → R.eq 15 19 = false → R.eq 15 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 3 0 6 4 2 rfl
  have hr4040 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 12 = false → R.eq 9 13 = false → R.eq 9 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 6 4 3 5 2 rfl
  have hr4026 : R.eq 9 13 = false → R.eq 9 11 = false → R.eq 9 0 = false → R.eq 13 11 = false → R.eq 13 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 4 3 5 1 0 rfl
  have c4201 : R.eq 1 18 = false → R.eq 8 15 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4036; let u2 := hm4050; hr4035 (R.symmF u1) a1 a2 u0 a0 u2
  have c4210 : R.eq 1 7 = false → R.eq 1 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4082; let u2 := hm4137; hr4053 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4216 : R.eq 13 15 = false → R.eq 14 15 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4123; let u2 := hm4187; hr4059 u0 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u2
  have c4219 : R.eq 9 15 = false → R.eq 13 15 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4097; let u2 := hm4138; hr4063 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4223 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4062; let u1 := hm4075; let u2 := hm4141; hr4069 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4224 : R.eq 9 15 = false → R.eq 14 15 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4075; let u2 := hm4103; hr4071 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4228 : R.eq 2 13 = false → R.eq 2 18 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4123; let u2 := hm4150; hr4080 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4231 : R.eq 3 8 = false → R.eq 3 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4078; let u2 := hm4118; hr4085 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4236 : R.eq 6 13 = false → R.eq 13 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4102; let u2 := hm4187; hr4090 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4240 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4062; let u2 := hm4075; hr4094 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4246 : R.eq 2 20 = false → R.eq 5 11 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4070; let u2 := hm4133; hr4104 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4251 : R.eq 1 9 = false → R.eq 1 13 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4097; let u1 := hm4112; let u2 := hm4151; hr4109 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4258 : R.eq 4 6 = false → R.eq 6 18 = false → R.eq 4 15 = false → False := fun a0 a1 a2 => let u0 := hm4043; let u1 := hm4050; let u2 := hm4102; hr4119 u2 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u0)
  have c4268 : R.eq 9 10 = false → R.eq 9 15 = false → R.eq 13 15 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4038; let u2 := hm4097; let u3 := hm4110; let u4 := hm4138; let u5 := r4_1 hr4184 u3 (R.symmF a0) u0 (R.symmF a1) (R.symmF u4); let u6 := of_f (fun u_h => c4219 a1 a2 u_h); R.transC u5 (R.symm 13 19 u6) u1
  have c4270 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4097; let u1 := hm4138; let u2 := hm4150; hr4135 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c4298 : R.eq 7 10 = false → R.eq 10 19 = false → R.eq 7 15 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4032; let u2 := hm4110; hr4172 u2 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u0)
  have c4305 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4075; let u2 := hm4081; hr4179 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4310 : R.eq 9 10 = false → R.eq 10 19 = false → R.eq 9 15 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4110; let u2 := hm4138; hr4184 u1 a1 (R.symmF a0) u0 (R.symmF a2) (R.symmF u2)
  have c4318 : R.eq 14 15 = true → R.eq 19 20 = true → False := fun a0 _ => let u0 := hm4006; let u1 := hm4016; let u2 := hm4032; let u3 := hm4038; let u4 := hm4075; let u5 := hm4078; let u6 := hm4081; let u7 := hm4097; let u8 := hm4100; let u9 := hm4110; let u10 := hm4118; let u11 := hm4138; let u12 := hm4141; let u13 := hm4142; let u14 := hm4153; let u15 := hm4161; let u16 := hm4187; let u17 := R.transF1 a0 u1; let u18 := R.transF1 (R.symm 14 15 a0) u5; let u19 := R.transF1 (R.symm 14 15 a0) u16; let u20 := R.transF1 (R.symm 14 15 a0) u4; let u21 := of_f (fun u_h => c4268 u_h u20 u19); let u22 := of_f (fun u_h => c4219 u20 u19 u_h); let u23 := R.transF1 (R.symm 9 10 u21) u6; let u24 := R.transF1 (R.symm 13 19 u22) u3; let u25 := R.symm 10 8 (r4_2 hr4025 u9 u24 u2 (R.symmF u18) (R.symmF u13)); let u26 := R.transF1 u25 u23; let u27 := R.transF1 a0 u15; let u28 := R.transF1 (R.symm 14 15 a0) u14; let u29 := of_f (fun u_h => c4298 u_h u24 u28); let u30 := of_f (fun u_h => c4231 u26 u17 u_h); let u31 := R.trans 7 10 9 u29 (R.symm 9 10 u21); let u32 := R.transF1 (R.symm 7 9 u31) u0; let u33 := of_f (fun u_h => c4223 u32 u27 u_h); R.transC u33 (R.symm 5 14 u30) u8
  have c4319 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4014; let u1 := hm4036; let u2 := hm4043; let u3 := hm4047; let u4 := hm4050; let u5 := hm4062; let u6 := hm4067; let u7 := hm4075; let u8 := hm4078; let u9 := hm4097; let u10 := hm4102; let u11 := hm4103; let u12 := hm4118; let u13 := hm4123; let u14 := hm4130; let u15 := hm4133; let u16 := hm4137; let u17 := hm4138; let u18 := hm4141; let u19 := hm4150; let u20 := hm4161; let u21 := hm4187; let u22 := of_t (fun u_h => c4318 u_h a0); let u23 := R.transF1 (R.symm 19 20 a0) u17; let u24 := of_f (fun u_h => c4224 u_h u22 u23); let u25 := R.transF1 u24 u20; let u26 := R.transF1 (R.symm 9 15 u24) u5; let u27 := R.transF1 (R.symm 9 15 u24) (R.symmF u9); let u28 := of_f (fun u_h => c4236 u_h u27 u22); let u29 := of_f (fun u_h => c4216 u27 u22 u_h); let u30 := R.transF2 (R.symm 6 13 u28) u13; let u31 := R.transF1 u29 u6; let u32 := R.transF1 (R.symm 14 18 u29) u8; let u33 := R.transF1 u29 u2; let u34 := of_f (fun u_h => c4258 u_h u30 u26); let u35 := of_f (fun u_h => c4305 u31 u_h u23); let u36 := of_f (fun u_h => c4240 u33 u_h u23); let u37 := of_f (fun u_h => c4223 u25 u_h u33); let u38 := R.transF1 (R.symm 4 6 u34) u0; let u39 := R.transF1 (R.symm 3 20 u35) (R.symmF u12); let u40 := R.transF1 (R.symm 4 20 u36) u0; let u41 := R.trans 0 14 18 u37 u29; let u42 := R.transF2 (R.symm 0 14 u37) (R.symmF u21); let u43 := R.transF1 (R.symm 6 13 u28) u38; let u44 := of_f (fun u_h => c4246 u40 u_h u39); let u45 := R.transF1 (R.symm 0 18 u41) (R.symmF u14); let u46 := r4_4 hr4072 (R.symmF u19) (R.symmF u42) u27 (R.symmF u14) u20; let u47 := of_f (fun u_h => c4228 u43 u_h u45); let u48 := R.transF1 (R.symm 5 11 u44) (R.symmF u3); let u49 := R.transF1 (R.symm 11 15 u46) u48; let u50 := R.transF1 (R.symm 2 18 u47) u16; c4201 u50 u49 u32
  have c4320 : R.eq 14 15 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4014; let u1 := hm4036; let u2 := hm4043; let u3 := hm4047; let u4 := hm4050; let u5 := hm4062; let u6 := hm4067; let u7 := hm4075; let u8 := hm4078; let u9 := hm4097; let u10 := hm4102; let u11 := hm4103; let u12 := hm4118; let u13 := hm4123; let u14 := hm4130; let u15 := hm4133; let u16 := hm4137; let u17 := hm4141; let u18 := hm4150; let u19 := hm4161; let u20 := hm4187; let u21 := of_f (fun u_h => c4224 u_h a0 a1); let u22 := R.transF1 u21 u19; let u23 := R.transF1 (R.symm 9 15 u21) u5; let u24 := R.transF1 (R.symm 9 15 u21) (R.symmF u9); let u25 := of_f (fun u_h => c4236 u_h u24 a0); let u26 := of_f (fun u_h => c4216 u24 a0 u_h); let u27 := R.transF2 (R.symm 6 13 u25) u13; let u28 := R.transF1 u26 u6; let u29 := of_f (fun u_h => c4305 u28 u_h a1); let u30 := R.transF1 (R.symm 14 18 u26) u8; let u31 := R.transF1 u26 u2; let u32 := of_f (fun u_h => c4258 u_h u27 u23); let u33 := R.transF1 (R.symm 3 20 u29) (R.symmF u12); let u34 := of_f (fun u_h => c4240 u31 u_h a1); let u35 := of_f (fun u_h => c4223 u22 u_h u31); let u36 := R.transF1 (R.symm 4 6 u32) u0; let u37 := R.transF1 (R.symm 4 20 u34) u0; let u38 := R.trans 0 14 18 u35 u26; let u39 := R.transF2 (R.symm 0 14 u35) (R.symmF u20); let u40 := R.transF1 (R.symm 6 13 u25) u36; let u41 := of_f (fun u_h => c4246 u37 u_h u33); let u42 := R.transF1 (R.symm 0 18 u38) (R.symmF u14); let u43 := r4_4 hr4072 (R.symmF u18) (R.symmF u39) u24 (R.symmF u14) u19; let u44 := of_f (fun u_h => c4228 u40 u_h u42); let u45 := R.transF1 (R.symm 5 11 u41) (R.symmF u3); let u46 := R.transF1 (R.symm 11 15 u43) u45; let u47 := R.transF1 (R.symm 2 18 u44) u16; c4201 u47 u46 u30
  have c4321 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4016; let u1 := hm4032; let u2 := hm4038; let u3 := hm4075; let u4 := hm4078; let u5 := hm4081; let u6 := hm4097; let u7 := hm4110; let u8 := hm4138; let u9 := hm4142; let u10 := hm4187; let u11 := of_t (fun u_h => c4319 u_h); let u12 := of_f (fun u_h => c4320 u_h a0); let u13 := R.transF1 u12 u0; let u14 := R.transF1 (R.symm 14 15 u12) u4; let u15 := R.transF1 (R.symm 14 15 u12) u10; let u16 := R.transF1 (R.symm 14 15 u12) u3; let u17 := of_f (fun u_h => c4268 u_h u16 u15); let u18 := of_f (fun u_h => c4305 u13 u_h a0); let u19 := of_f (fun u_h => c4219 u16 u15 u_h); let u20 := R.transF1 (R.symm 13 19 u19) u2; let u21 := R.transF1 (R.symm 9 10 u17) u5; let u22 := R.transF2 (R.symm 3 20 u18) (R.symmF u11); let u23 := R.symm 10 8 (r4_2 hr4025 u7 u20 u1 (R.symmF u14) (R.symmF u9)); let u24 := r4_2 hr4012 u0 u22 u1 (R.symmF u14) (R.symmF u9); R.transC u24 u23 u21
  exact let u0 := hm3995; let u1 := hm4001; let u2 := hm4006; let u3 := hm4021; let u4 := hm4038; let u5 := hm4070; let u6 := hm4076; let u7 := hm4082; let u8 := hm4097; let u9 := hm4103; let u10 := hm4112; let u11 := hm4130; let u12 := hm4137; let u13 := hm4138; let u14 := hm4150; let u15 := hm4151; let u16 := hm4161; let u17 := of_f (fun u_h => c4321 u_h); let u18 := R.transF2 (R.symm 9 20 u17) (R.symmF u1); let u19 := R.transF2 (R.symm 9 20 u17) (R.symmF u9); let u20 := R.transF2 (R.symm 9 20 u17) (R.symmF u6); let u21 := R.transF2 (R.symm 9 20 u17) (R.symmF u5); let u22 := of_f (fun u_h => c4310 u18 u_h u19); let u23 := of_f (fun u_h => c4268 u18 u19 u_h); let u24 := R.transF1 (R.symm 10 19 u22) (R.symmF u4); let u25 := R.transF1 u23 u16; let u26 := R.transF1 u23 u3; let u27 := R.symm 19 12 (r4_2 hr4040 (R.symmF u13) (R.symmF u24) u8 u20 (R.symmF u10)); let u28 := of_f (fun u_h => c4270 u21 u_h u24); let u29 := R.symm 9 0 (r4_2 hr4026 u8 u21 (R.symmF u14) (R.symmF u25) (R.symmF u11)); let u30 := of_f (fun u_h => c4251 u_h u26 u20); let u31 := R.transF1 (R.symm 12 19 u27) u15; let u32 := R.transF1 (R.symm 11 19 u28) u0; let u33 := R.transF1 (R.symm 0 9 u29) (R.symmF u2); let u34 := R.transF2 (R.symm 1 9 u30) (R.symmF u33); c4210 u34 u31 u32

theorem bad24_26 : ¬ PathGood 2 4 (codeToTourney 7 41120) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 41120 c
  have hm4000 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4096 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4126 : R.eq 15 20 = false := hm2_of hnomono 0 6 5 rfl
  have hm4016 : R.eq 3 15 = false := hm2_of hnomono 3 0 6 rfl
  have hm4056 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4137 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4059 : R.eq 15 18 = false := hm2_of hnomono 0 6 3 rfl
  have hm4143 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4207 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4052 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4053 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4122 : R.eq 6 15 = false := hm2_of hnomono 4 0 6 rfl
  have hm4164 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4036 : R.eq 15 19 = false := hm2_of hnomono 0 6 4 rfl
  have hm4115 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4156 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4005 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4073 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4087 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4162 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4082 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4179 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm4055 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4163 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4089 : R.eq 7 16 = false := R.symmF (hm2_of hnomono 6 1 4 rfl)
  have hm4128 : R.eq 7 9 = false := hm2_of hnomono 1 4 3 rfl
  have hm4044 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4131 : R.eq 10 15 = false := hm2_of hnomono 5 0 6 rfl
  have hm4097 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm3997 : R.eq 15 17 = false := hm2_of hnomono 0 6 2 rfl
  have hm4012 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm4035 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4119 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4184 : R.eq 0 15 = false := hm2_of hnomono 1 0 6 rfl
  have hm4024 : R.eq 1 15 = false := hm2_of hnomono 2 0 6 rfl
  have hm4039 : R.eq 15 16 = false := hm2_of hnomono 0 6 1 rfl
  have hm4177 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4077 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4001 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4148 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4150 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4176 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm4004 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm4034 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4042 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4095 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4133 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4135 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4091 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4188 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hr4020 : R.eq 15 20 = false → R.eq 15 14 = false → R.eq 15 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 0 6 5 4 2 rfl
  have hr4022 : R.eq 3 15 = false → R.eq 3 20 = false → R.eq 3 14 = false → R.eq 15 20 = false → R.eq 15 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 3 0 6 5 4 rfl
  have hr4069 : R.eq 8 5 = false → R.eq 8 3 = false → R.eq 8 15 = false → R.eq 5 3 = false → R.eq 5 15 = false → R.eq 3 15 = false → False := hr4_of hnorain 4 2 3 0 6 rfl
  have hr4070 : R.eq 15 18 = false → R.eq 15 13 = false → R.eq 15 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 0 6 3 5 4 rfl
  have hr4185 : R.eq 4 7 = false → R.eq 4 6 = false → R.eq 4 15 = false → R.eq 7 6 = false → R.eq 7 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 3 1 4 0 6 rfl
  have hr4211 : R.eq 7 6 = false → R.eq 7 15 = false → R.eq 7 18 = false → R.eq 6 15 = false → R.eq 6 18 = false → R.eq 15 18 = false → False := hr4_of hnorain 1 4 0 6 3 rfl
  have hr4074 : R.eq 15 19 = false → R.eq 15 9 = false → R.eq 15 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 0 6 4 3 5 rfl
  have hr4075 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 13 14 = false → R.eq 13 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 6 3 5 4 0 rfl
  have hr4081 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr4084 : R.eq 15 20 = false → R.eq 15 14 = false → R.eq 15 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 0 6 5 4 3 rfl
  have hr4093 : R.eq 20 11 = false → R.eq 20 7 = false → R.eq 20 6 = false → R.eq 11 7 = false → R.eq 11 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 6 5 1 4 0 rfl
  have hr4108 : R.eq 13 14 = false → R.eq 13 6 = false → R.eq 13 15 = false → R.eq 14 6 = false → R.eq 14 15 = false → R.eq 6 15 = false → False := hr4_of hnorain 3 5 4 0 6 rfl
  have hr4109 : R.eq 15 20 = false → R.eq 15 11 = false → R.eq 15 7 = false → R.eq 20 11 = false → R.eq 20 7 = false → R.eq 11 7 = false → False := hr4_of hnorain 0 6 5 1 4 rfl
  have hr4110 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr4113 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4114 : R.eq 15 19 = false → R.eq 15 8 = false → R.eq 15 5 = false → R.eq 19 8 = false → R.eq 19 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 0 6 4 2 3 rfl
  have hr4127 : R.eq 15 19 = false → R.eq 15 8 = false → R.eq 15 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 0 6 4 2 1 rfl
  have hr4146 : R.eq 16 7 = false → R.eq 16 9 = false → R.eq 16 13 = false → R.eq 7 9 = false → R.eq 7 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 6 1 4 3 5 rfl
  have hr4204 : R.eq 10 15 = false → R.eq 10 19 = false → R.eq 10 9 = false → R.eq 15 19 = false → R.eq 15 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 0 6 4 3 rfl
  have hr4180 : R.eq 9 3 = false → R.eq 9 15 = false → R.eq 9 20 = false → R.eq 3 15 = false → R.eq 3 20 = false → R.eq 15 20 = false → False := hr4_of hnorain 4 3 0 6 5 rfl
  have hr4191 : R.eq 15 17 = false → R.eq 15 5 = false → R.eq 15 13 = false → R.eq 17 5 = false → R.eq 17 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 0 6 2 3 5 rfl
  have hr4197 : R.eq 8 5 = false → R.eq 8 4 = false → R.eq 8 0 = false → R.eq 5 4 = false → R.eq 5 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 4 2 3 1 0 rfl
  have hr4198 : R.eq 4 0 = false → R.eq 4 15 = false → R.eq 4 19 = false → R.eq 0 15 = false → R.eq 0 19 = false → R.eq 15 19 = false → False := hr4_of hnorain 3 1 0 6 4 rfl
  have hr4202 : R.eq 12 1 = false → R.eq 12 15 = false → R.eq 12 16 = false → R.eq 1 15 = false → R.eq 1 16 = false → R.eq 15 16 = false → False := hr4_of hnorain 5 2 0 6 1 rfl
  have hr4030 : R.eq 10 15 = false → R.eq 10 19 = false → R.eq 10 8 = false → R.eq 15 19 = false → R.eq 15 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 0 6 4 2 rfl
  have hr4029 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 13 14 = false → R.eq 13 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 6 3 5 4 2 rfl
  have hr4014 : R.eq 3 15 = false → R.eq 3 19 = false → R.eq 3 8 = false → R.eq 15 19 = false → R.eq 15 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 3 0 6 4 2 rfl
  have hr4048 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 12 = false → R.eq 9 13 = false → R.eq 9 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 6 4 3 5 2 rfl
  have c4216 : R.eq 8 15 = false → R.eq 14 15 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4096; let u2 := hm4126; hr4020 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4217 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4016; let u2 := hm4126; hr4022 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4233 : R.eq 3 8 = false → R.eq 5 15 = false → R.eq 8 15 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4056; let u2 := hm4137; hr4069 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4234 : R.eq 13 15 = false → R.eq 14 15 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4059; let u1 := hm4143; let u2 := hm4207; hr4070 u0 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u2
  have c4236 : R.eq 4 15 = false → R.eq 7 15 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4052; let u1 := hm4053; let u2 := hm4059; let u3 := hm4122; let u4 := hm4164; let u5 := r4_1 hr4185 u1 a0 (R.symmF u4) a1 u3; let u6 := R.transF2 u5 u0; hr4211 (R.symmF u4) a1 a2 u3 u6 u2
  have c4237 : R.eq 9 15 = false → R.eq 13 15 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4115; let u2 := hm4156; hr4074 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4238 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4143; let u2 := hm4207; hr4075 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u0)
  have c4242 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4073; let u1 := hm4087; let u2 := hm4162; hr4081 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4244 : R.eq 9 15 = false → R.eq 14 15 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4087; let u2 := hm4126; hr4084 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4246 : R.eq 6 11 = false → R.eq 6 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4082; let u1 := hm4164; let u2 := hm4179; hr4093 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4257 : R.eq 6 13 = false → R.eq 13 15 = false → R.eq 14 15 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4122; let u2 := hm4207; hr4108 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4258 : R.eq 7 15 = false → R.eq 11 15 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4082; let u1 := hm4126; let u2 := hm4179; hr4109 u1 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u2)
  have c4259 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4055; let u2 := hm4096; hr4110 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4262 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4073; let u2 := hm4087; hr4113 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4263 : R.eq 5 15 = false → R.eq 8 15 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4056; let u2 := hm4163; hr4114 u0 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c4271 : R.eq 2 15 = false → R.eq 8 15 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4055; let u2 := hm4163; hr4127 u0 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c4284 : R.eq 7 13 = false → R.eq 9 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4089; let u1 := hm4115; let u2 := hm4128; hr4146 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4288 : R.eq 9 10 = false → R.eq 9 15 = false → R.eq 13 15 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4044; let u2 := hm4115; let u3 := hm4131; let u4 := hm4156; let u5 := r4_1 hr4204 u3 (R.symmF a0) u0 (R.symmF a1) (R.symmF u4); let u6 := of_f (fun u_h => c4237 a1 a2 u_h); R.transC u5 (R.symm 13 19 u6) u1
  have c4309 : R.eq 3 20 = false → R.eq 9 15 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4097; let u2 := hm4126; hr4180 (R.symmF u1) a1 a2 u0 a0 u2
  have c4313 : R.eq 4 6 = false → R.eq 4 15 = false → R.eq 7 15 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4122; let u2 := hm4164; hr4185 u0 a0 a1 (R.symmF u2) a2 u1
  have c4318 : R.eq 5 15 = false → R.eq 13 15 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4012; let u2 := hm4035; hr4191 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4324 : R.eq 0 5 = false → R.eq 0 8 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm4056; let u1 := hm4119; let u2 := hm4162; hr4197 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4325 : R.eq 0 19 = false → R.eq 4 15 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4162; let u2 := hm4184; hr4198 (R.symmF u1) a1 a2 u2 a0 u0
  have c4326 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4087; let u1 := hm4126; let u2 := of_f (fun u_h => c4309 a1 u_h a2); let u3 := R.transF1 (R.symm 9 15 u2) (R.symmF u0); c4217 a0 a1 u3
  have c4329 : R.eq 1 16 = false → R.eq 12 15 = false → R.eq 12 16 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4039; let u2 := hm4177; hr4202 (R.symmF u2) a1 a2 u0 a0 u1
  have c4331 : R.eq 9 10 = false → R.eq 10 19 = false → R.eq 9 15 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4131; let u2 := hm4156; hr4204 u1 a1 (R.symmF a0) u0 (R.symmF a2) (R.symmF u2)
  have c4338 : R.eq 18 20 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4016; let u2 := hm4077; let u3 := hm4115; let u4 := hm4143; let u5 := hm4156; let u6 := hm4207; let u7 := R.transF1 (R.symm 18 20 a0) u2; let u8 := R.transF1 a0 u0; let u9 := R.transF1 (R.symm 19 20 a1) u5; let u10 := of_f (fun u_h => c4326 u_h u7 u9); let u11 := of_f (fun u_h => c4309 u7 u_h u9); let u12 := R.transF2 u10 u1; let u13 := R.transF1 (R.symm 9 15 u11) (R.symmF u3); c4234 u13 u12 u8
  have c4339 : R.eq 14 15 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4001; let u1 := hm4016; let u2 := hm4036; let u3 := hm4044; let u4 := hm4052; let u5 := hm4059; let u6 := hm4073; let u7 := hm4087; let u8 := hm4096; let u9 := hm4115; let u10 := hm4119; let u11 := hm4126; let u12 := hm4131; let u13 := hm4137; let u14 := hm4143; let u15 := hm4148; let u16 := hm4150; let u17 := hm4156; let u18 := hm4163; let u19 := hm4164; let u20 := hm4179; let u21 := hm4184; let u22 := hm4207; let u23 := R.transF1 a0 u1; let u24 := R.transF1 (R.symm 14 15 a0) u22; let u25 := R.transF1 (R.symm 14 15 a0) u8; let u26 := R.transF1 (R.symm 14 15 a0) u7; let u27 := R.transF1 (R.symm 19 20 a1) u15; let u28 := R.transF1 (R.symm 19 20 a1) u17; let u29 := of_f (fun u_h => c4326 u23 u_h u28); let u30 := of_f (fun u_h => c4288 u_h u26 u24); let u31 := of_f (fun u_h => c4237 u26 u24 u_h); let u32 := R.transF2 (R.symm 3 20 u29) (R.symmF u0); let u33 := R.transF1 u31 u15; let u34 := R.transF1 (R.symm 13 19 u31) u3; let u35 := R.symm 10 8 (r4_2 hr4030 u12 u34 u2 (R.symmF u25) (R.symmF u18)); let u36 := R.transF1 u35 u32; let u37 := R.transF2 (R.symm 14 15 a0) u5; let u38 := of_f (fun u_h => c4233 u36 u_h u25); let u39 := R.transF1 (R.symm 9 10 u30) u6; let u40 := R.transF1 u31 u18; let u41 := of_f (fun u_h => c4238 u33 u_h u37); let u42 := R.transF1 u35 u39; let u43 := R.transF1 u38 u21; let u44 := R.transF1 (R.symm 5 15 u38) u10; let u45 := R.symm 18 8 (r4_2 hr4029 (R.symmF u14) (R.symmF u37) u22 (R.symmF u40) (R.symmF u8)); let u46 := R.transF1 u41 u4; let u47 := of_f (fun u_h => c4313 u46 u44 u_h); let u48 := of_f (fun u_h => c4324 u43 u_h u42); let u49 := R.trans 6 18 8 u41 (R.symm 8 18 u45); let u50 := R.transF2 (R.symm 7 15 u47) u11; let u51 := of_f (fun u_h => c4246 u_h u27 u50); let u52 := R.transF2 u48 u16; R.transC (R.symm 6 8 u49) u51 u52
  have c4340 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4073; let u1 := hm4087; let u2 := hm4115; let u3 := hm4122; let u4 := hm4126; let u5 := hm4128; let u6 := hm4148; let u7 := hm4156; let u8 := hm4164; let u9 := hm4176; let u10 := hm4179; let u11 := hm4207; let u12 := of_t (fun u_h => c4339 u_h a0); let u13 := of_t (fun u_h => c4338 u_h a0); let u14 := R.transF1 (R.symm 19 20 a0) u6; let u15 := R.transF1 (R.symm 19 20 a0) u7; let u16 := of_f (fun u_h => c4244 u_h u12 u15); let u17 := R.transF1 (R.symm 9 15 u16) u0; let u18 := R.transF1 (R.symm 9 15 u16) u5; let u19 := R.transF1 (R.symm 9 15 u16) (R.symmF u2); let u20 := of_f (fun u_h => c4236 u17 u18 u_h); let u21 := of_f (fun u_h => c4257 u_h u19 u12); let u22 := R.transF2 (R.symm 7 18 u20) u13; let u23 := R.transF2 (R.symm 6 13 u21) (R.symmF u9); c4246 u23 u14 u22
  have c4341 : R.eq 8 20 = false → R.eq 5 6 = false → R.eq 6 20 = true → R.eq 14 15 = false → R.eq 2 14 = false → False := fun a0 _ a2 a3 a4 => let u0 := hm4004; let u1 := hm4034; let u2 := hm4052; let u3 := hm4056; let u4 := hm4073; let u5 := hm4096; let u6 := hm4115; let u7 := hm4122; let u8 := hm4126; let u9 := hm4143; let u10 := hm4148; let u11 := hm4156; let u12 := hm4164; let u13 := hm4176; let u14 := hm4179; let u15 := hm4207; let u16 := of_f (fun u_h => c4259 a4 u_h a0); let u17 := of_f (fun u_h => c4216 u_h a3 a0); let u18 := R.transF1 (R.symm 8 15 u17) u0; let u19 := R.transF1 (R.symm 6 20 a2) (R.symmF u12); let u20 := of_f (fun u_h => c4258 u18 u_h u19); let u21 := R.transF1 (R.symm 11 15 u20) (R.symmF u13); let u22 := of_f (fun u_h => c4257 u_h u21 a3); let u23 := of_f (fun u_h => c4234 u21 a3 u_h); let u24 := R.transF1 u23 u2; let u25 := R.transF1 (R.symm 2 20 u16) (R.symmF u1); let u26 := R.transF1 (R.symm 8 15 u17) u3; let u27 := R.transF2 u22 u10; let u28 := of_f (fun u_h => c4237 u_h u21 u27); let u29 := R.transF2 (R.symm 9 15 u28) u8; let u30 := R.transF1 (R.symm 9 15 u28) u4; let u31 := of_f (fun u_h => c4262 u24 u_h u29); let u32 := of_f (fun u_h => c4313 u_h u30 u18); let u33 := R.trans 4 6 13 u32 u22; let u34 := R.trans 13 4 20 (R.symm 4 13 u33) u31; let u35 := R.transF2 (R.symm 13 20 u34) (R.symmF u25); c4318 u26 u21 u35
  have c4342 : R.eq 14 15 = false → R.eq 9 20 = false → R.eq 18 20 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4039; let u2 := hm4042; let u3 := hm4052; let u4 := hm4073; let u5 := hm4087; let u6 := hm4095; let u7 := hm4115; let u8 := hm4122; let u9 := hm4126; let u10 := hm4128; let u11 := hm4133; let u12 := hm4135; let u13 := hm4143; let u14 := hm4148; let u15 := hm4162; let u16 := hm4163; let u17 := hm4164; let u18 := hm4176; let u19 := hm4179; let u20 := hm4184; let u21 := hm4207; let u22 := of_f (fun u_h => c4244 u_h a0 a1); let u23 := R.transF1 (R.symm 9 15 u22) (R.symmF u7); let u24 := of_f (fun u_h => c4234 u23 a0 u_h); let u25 := R.transF1 u22 u20; let u26 := R.transF1 (R.symm 9 15 u22) u4; let u27 := R.transF1 (R.symm 9 15 u22) u10; let u28 := R.transF2 (R.symm 9 15 u22) u1; let u29 := of_f (fun u_h => c4257 u_h u23 a0); let u30 := R.transF1 u24 u3; let u31 := of_f (fun u_h => c4313 u_h u26 u27); let u32 := of_f (fun u_h => c4236 u26 u27 u_h); let u33 := R.transF1 (R.symm 6 13 u29) (R.symmF u17); let u34 := R.transF2 (R.symm 6 13 u29) (R.symmF u18); let u35 := R.transF1 u29 u0; let u36 := of_f (fun u_h => c4262 u30 u_h a1); let u37 := of_f (fun u_h => c4242 u25 u_h u30); let u38 := R.transF2 (R.symm 4 6 u31) u14; let u39 := R.trans 4 6 13 u31 u29; let u40 := R.transF2 (R.symm 7 18 u32) a2; let u41 := of_f (fun u_h => c4284 u33 u28 u_h); let u42 := of_f (fun u_h => c4246 u34 u_h u40); let u43 := R.transF1 (R.symm 0 14 u37) (R.symmF u6); let u44 := of_f (fun u_h => c4325 u_h u26 u38); let u45 := R.trans 13 4 20 (R.symm 4 13 u39) u36; let u46 := R.transF1 (R.symm 13 16 u41) u11; let u47 := of_f (fun u_h => c4341 u_h u35 u42 a0 u43); let u48 := R.transF1 (R.symm 0 19 u44) (R.symmF u6); let u49 := R.trans 16 13 20 (R.symm 13 16 u41) u45; let u50 := R.transF1 (R.symm 8 20 u47) u2; let u51 := R.transF2 (R.symm 8 20 u47) (R.symmF u9); let u52 := of_f (fun u_h => c4271 u_h u51 u48); let u53 := R.transF1 u49 u50; let u54 := R.transF1 (R.symm 2 15 u52) (R.symmF u12); c4329 u53 u54 u46
  have c4343 : R.eq 9 20 = false → R.eq 18 20 = false → False := fun a0 a1 => let u0 := hm4001; let u1 := hm4016; let u2 := hm4036; let u3 := hm4044; let u4 := hm4087; let u5 := hm4096; let u6 := hm4115; let u7 := hm4131; let u8 := hm4156; let u9 := hm4163; let u10 := hm4207; let u11 := of_t (fun u_h => c4340 u_h); let u12 := of_f (fun u_h => c4342 u_h a0 a1); let u13 := R.transF1 u12 u1; let u14 := of_f (fun u_h => c4326 u13 u_h a0); let u15 := R.transF1 (R.symm 14 15 u12) u10; let u16 := R.transF1 (R.symm 14 15 u12) u5; let u17 := R.transF1 (R.symm 14 15 u12) u4; let u18 := R.transF2 (R.symm 3 20 u14) (R.symmF u11); let u19 := R.transF2 (R.symm 3 20 u14) (R.symmF u0); let u20 := of_f (fun u_h => c4237 u17 u15 u_h); let u21 := R.transF1 (R.symm 13 19 u20) u3; let u22 := r4_2 hr4014 u1 u18 u2 (R.symmF u16) (R.symmF u9); let u23 := R.symm 10 8 (r4_2 hr4030 u7 u21 u2 (R.symmF u16) (R.symmF u9)); R.transC u22 u23 u19
  have c4344 : R.eq 9 20 = true → False := fun a0 => let u0 := hm4001; let u1 := hm4004; let u2 := hm4012; let u3 := hm4044; let u4 := hm4091; let u5 := hm4115; let u6 := hm4126; let u7 := hm4128; let u8 := hm4133; let u9 := hm4156; let u10 := hm4163; let u11 := hm4176; let u12 := hm4179; let u13 := hm4188; let u14 := R.transF2 (R.symm 9 20 a0) (R.symmF u0); let u15 := R.transF2 (R.symm 9 20 a0) (R.symmF u6); let u16 := R.transF2 (R.symm 9 20 a0) (R.symmF u4); let u17 := R.transF1 (R.symm 9 20 a0) u7; let u18 := of_f (fun u_h => c4331 u14 u_h u15); let u19 := of_f (fun u_h => c4288 u14 u15 u_h); let u20 := R.transF1 (R.symm 10 19 u18) (R.symmF u3); let u21 := R.transF1 (R.symm 13 15 u19) u11; let u22 := R.transF1 (R.symm 13 15 u19) u2; let u23 := R.symm 19 12 (r4_2 hr4048 (R.symmF u9) (R.symmF u20) u5 u16 (R.symmF u8)); let u24 := of_f (fun u_h => c4258 u_h u21 u17); let u25 := R.transF1 (R.symm 12 19 u23) u13; let u26 := R.transF1 (R.symm 7 15 u24) (R.symmF u1); c4263 u22 u26 u25
  exact let u0 := hm4000; let u1 := hm4016; let u2 := hm4077; let u3 := hm4115; let u4 := hm4143; let u5 := hm4207; let u6 := of_t (fun u_h => c4344 u_h); let u7 := of_f (fun u_h => c4343 u6 u_h); let u8 := R.transF1 (R.symm 18 20 u7) u2; let u9 := R.transF1 u7 u0; let u10 := of_f (fun u_h => c4326 u_h u8 u6); let u11 := of_f (fun u_h => c4309 u8 u_h u6); let u12 := R.transF2 u10 u1; let u13 := R.transF1 (R.symm 9 15 u11) (R.symmF u3); c4234 u13 u12 u9

theorem bad24_27 : ¬ PathGood 2 4 (codeToTourney 7 73761) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 73761 c
  have hm4008 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm4043 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4131 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4024 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4053 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4120 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4002 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4114 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4166 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4064 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4165 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4086 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4125 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4049 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4099 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4137 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4026 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4029 : R.eq 16 17 = false := hm2_of hnomono 1 6 2 rfl
  have hm4032 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4103 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4033 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4089 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4075 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4104 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4077 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4157 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4088 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4072 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4106 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4170 : R.eq 0 16 = false := hm2_of hnomono 0 1 6 rfl
  have hm4011 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4014 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4051 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4066 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4068 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4139 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4042 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4052 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4105 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4037 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4147 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm3999 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4000 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4056 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4136 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hr4041 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 13 = false → R.eq 8 5 = false → R.eq 8 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 6 4 2 3 5 rfl
  have hr4047 : R.eq 4 16 = false → R.eq 4 19 = false → R.eq 4 6 = false → R.eq 16 19 = false → R.eq 16 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 3 1 6 4 0 rfl
  have hr4050 : R.eq 18 13 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 13 14 = false → R.eq 13 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 6 3 5 4 0 rfl
  have hr4054 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 1 6 5 4 3 rfl
  have hr4057 : R.eq 16 19 = false → R.eq 16 9 = false → R.eq 16 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 1 6 4 3 5 rfl
  have hr4085 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4108 : R.eq 18 13 = false → R.eq 18 12 = false → R.eq 18 1 = false → R.eq 13 12 = false → R.eq 13 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 6 3 5 2 0 rfl
  have hr4127 : R.eq 16 17 = false → R.eq 16 5 = false → R.eq 16 13 = false → R.eq 17 5 = false → R.eq 17 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 1 6 2 3 5 rfl
  have hr4140 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr4146 : R.eq 9 13 = false → R.eq 9 10 = false → R.eq 9 0 = false → R.eq 13 10 = false → R.eq 13 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 4 3 5 0 1 rfl
  have hr4152 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr4162 : R.eq 16 18 = false → R.eq 16 13 = false → R.eq 16 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 1 6 3 5 4 rfl
  have hr4169 : R.eq 13 14 = false → R.eq 13 6 = false → R.eq 13 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 3 5 4 0 1 rfl
  have hr4172 : R.eq 8 5 = false → R.eq 8 4 = false → R.eq 8 16 = false → R.eq 5 4 = false → R.eq 5 16 = false → R.eq 4 16 = false → False := hr4_of hnorain 4 2 3 1 6 rfl
  have hr3992 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr4065 : R.eq 13 14 = false → R.eq 13 7 = false → R.eq 13 16 = false → R.eq 14 7 = false → R.eq 14 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 3 5 4 1 6 rfl
  have hr4034 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 12 = false → R.eq 9 13 = false → R.eq 9 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 6 4 3 5 2 rfl
  have hr4069 : R.eq 9 13 = false → R.eq 9 12 = false → R.eq 9 2 = false → R.eq 13 12 = false → R.eq 13 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 4 3 5 2 1 rfl
  have hr4017 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 16 = false → R.eq 9 4 = false → R.eq 9 16 = false → R.eq 4 16 = false → False := hr4_of hnorain 5 4 3 1 6 rfl
  have hr3993 : R.eq 9 13 = false → R.eq 9 11 = false → R.eq 9 16 = false → R.eq 13 11 = false → R.eq 13 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 4 3 5 1 6 rfl
  have c4179 : R.eq 5 19 = false → R.eq 8 13 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4043; let u2 := hm4131; hr4041 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u0
  have c4183 : R.eq 4 6 = false → R.eq 6 16 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4053; let u2 := hm4120; hr4047 u0 a2 a0 u1 (R.symmF a1) (R.symmF u2)
  have c4185 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4114; let u2 := hm4166; hr4050 (R.symmF u1) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u0)
  have c4186 : R.eq 9 16 = false → R.eq 14 16 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4064; let u2 := hm4165; hr4054 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4187 : R.eq 9 16 = false → R.eq 13 16 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4086; let u2 := hm4125; hr4057 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4205 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4049; let u2 := hm4064; hr4085 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4219 : R.eq 1 13 = false → R.eq 1 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4099; let u1 := hm4114; let u2 := hm4137; hr4108 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4235 : R.eq 5 16 = false → R.eq 13 16 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4026; let u2 := hm4029; hr4127 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c4244 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4103; let u2 := hm4131; hr4140 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4249 : R.eq 0 9 = false → R.eq 0 13 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4086; let u2 := hm4089; hr4146 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4254 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4064; let u1 := hm4075; let u2 := hm4104; hr4152 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4263 : R.eq 13 16 = false → R.eq 14 16 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4077; let u1 := hm4114; let u2 := hm4166; hr4162 u0 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u2
  have c4268 : R.eq 0 13 = false → R.eq 0 14 = false → R.eq 6 13 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4157; let u2 := hm4166; hr4169 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4270 : R.eq 4 8 = false → R.eq 5 16 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4043; let u2 := hm4088; hr4172 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4272 : R.eq 14 16 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4024; let u2 := hm4043; let u3 := hm4064; let u4 := hm4072; let u5 := hm4086; let u6 := hm4088; let u7 := hm4106; let u8 := hm4120; let u9 := hm4125; let u10 := hm4131; let u11 := hm4166; let u12 := hm4170; let u13 := R.transF1 a0 u1; let u14 := R.transF1 (R.symm 14 16 a0) u11; let u15 := R.transF1 (R.symm 14 16 a0) u3; let u16 := R.transF1 (R.symm 19 20 a1) u9; let u17 := of_f (fun u_h => c4205 u13 u_h u16); let u18 := of_f (fun u_h => c4187 u15 u14 u_h); let u19 := R.transF1 u18 u8; let u20 := R.transF1 a0 u12; let u21 := R.transF1 (R.symm 19 20 a1) u10; let u22 := R.transF1 (R.symm 4 20 u17) (R.symmF u6); let u23 := of_f (fun u_h => c4268 u_h u20 u19); let u24 := R.symm 14 5 (r4_4 hr3992 (R.symmF u0) (R.symmF u21) (R.symmF u22) (R.symmF u4) (R.symmF u2)); let u25 := R.trans 0 13 19 u23 u18; let u26 := R.transF2 (R.symm 0 19 u25) (R.symmF u9); let u27 := of_f (fun u_h => c4254 u26 u20 u_h); R.transC u27 (R.symm 5 14 u24) u7
  have c4273 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4011; let u1 := hm4014; let u2 := hm4032; let u3 := hm4043; let u4 := hm4051; let u5 := hm4053; let u6 := hm4064; let u7 := hm4066; let u8 := hm4068; let u9 := hm4077; let u10 := hm4086; let u11 := hm4099; let u12 := hm4103; let u13 := hm4114; let u14 := hm4125; let u15 := hm4131; let u16 := hm4137; let u17 := hm4139; let u18 := hm4165; let u19 := hm4166; let u20 := hm4170; let u21 := of_t (fun u_h => c4272 u_h a0); let u22 := R.transF1 (R.symm 19 20 a0) u14; let u23 := of_f (fun u_h => c4186 u_h u21 u22); let u24 := R.transF1 u23 u20; let u25 := R.transF2 (R.symm 9 16 u23) u9; let u26 := R.transF1 (R.symm 9 16 u23) (R.symmF u10); let u27 := of_f (fun u_h => c4263 u26 u21 u_h); let u28 := R.symm 13 7 (r4_1 hr4065 u19 u26 (R.symmF u17) u21 u7); let u29 := R.transF1 u27 u4; let u30 := R.transF2 u28 u1; let u31 := of_f (fun u_h => c4254 u24 u_h u29); let u32 := R.transF1 (R.symm 0 14 u31) (R.symmF u12); let u33 := R.transF1 (R.symm 14 18 u27) u32; let u34 := R.transF1 a0 u8; let u35 := r4_4 hr4034 (R.symmF u14) (R.symmF u30) (R.symmF u34) u10 (R.symmF u11); let u36 := R.transF2 u35 u25; let u37 := of_f (fun u_h => c4219 u_h u33 u36); let u38 := R.transF1 (R.symm 1 13 u37) (R.symmF u2); let u39 := R.transF2 u37 u0; let u40 := of_f (fun u_h => c4179 u_h u38 u30); let u41 := of_f (fun u_h => c4235 u_h u26 u39); R.transC (R.symm 5 16 u41) u40 u5
  have c4274 : R.eq 5 19 = false → R.eq 4 19 = false → R.eq 13 16 = false → R.eq 13 19 = false → False := fun a0 _ a2 a3 => let u0 := hm4032; let u1 := hm4042; let u2 := hm4043; let u3 := hm4051; let u4 := hm4052; let u5 := hm4064; let u6 := hm4077; let u7 := hm4086; let u8 := hm4099; let u9 := hm4103; let u10 := hm4105; let u11 := hm4114; let u12 := hm4125; let u13 := hm4131; let u14 := hm4137; let u15 := hm4166; let u16 := hm4170; let u17 := of_f (fun u_h => c4187 u_h a2 a3); let u18 := R.transF1 u17 u16; let u19 := R.transF1 (R.symm 9 16 u17) (R.symmF u5); let u20 := R.transF2 (R.symm 9 16 u17) u6; let u21 := of_f (fun u_h => c4263 a2 u19 u_h); let u22 := R.transF1 u21 u3; let u23 := of_f (fun u_h => c4254 u18 u_h u22); let u24 := R.transF1 (R.symm 0 14 u23) (R.symmF u9); let u25 := R.transF1 (R.symm 14 18 u21) u24; let u26 := of_f (fun u_h => c4179 a0 u_h a3); let u27 := R.transF1 u17 u4; let u28 := R.transF1 (R.symm 8 13 u26) u0; let u29 := of_f (fun u_h => c4219 u28 u25 u_h); let u30 := R.transF1 u29 u20; let u31 := R.transF1 (R.symm 8 13 u26) u1; hr4069 u7 u30 (R.symmF u27) (R.symmF u8) (R.symmF u31) (R.symmF u10)
  have c4275 : R.eq 9 16 = true → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4011; let u1 := hm4014; let u2 := hm4037; let u3 := hm4051; let u4 := hm4053; let u5 := hm4066; let u6 := hm4077; let u7 := hm4086; let u8 := hm4099; let u9 := hm4103; let u10 := hm4114; let u11 := hm4125; let u12 := hm4137; let u13 := hm4139; let u14 := hm4147; let u15 := hm4165; let u16 := hm4166; let u17 := hm4170; let u18 := of_t (fun u_h => c4273 u_h); let u19 := R.transF1 a0 u17; let u20 := R.transF2 (R.symm 9 16 a0) u15; let u21 := R.transF2 (R.symm 9 16 a0) u6; let u22 := R.transF1 (R.symm 9 16 a0) (R.symmF u7); let u23 := of_f (fun u_h => c4263 u22 a1 u_h); let u24 := R.symm 13 7 (r4_1 hr4065 u16 u22 (R.symmF u13) a1 u5); let u25 := R.transF1 u23 u3; let u26 := R.transF1 u23 u2; let u27 := of_f (fun u_h => c4205 u26 u_h u20); let u28 := R.transF2 (R.symm 4 20 u27) (R.symmF u18); let u29 := R.transF2 u24 u1; let u30 := of_f (fun u_h => c4254 u19 u_h u25); let u31 := of_f (fun u_h => c4274 u_h u28 u22 u29); let u32 := R.transF1 (R.symm 0 14 u30) (R.symmF u9); let u33 := R.transF1 (R.symm 5 19 u31) (R.symmF u14); let u34 := r4_4 hr4034 (R.symmF u11) (R.symmF u29) (R.symmF u33) u7 (R.symmF u8); let u35 := R.transF2 (R.symm 5 19 u31) (R.symmF u4); let u36 := R.transF1 (R.symm 14 18 u23) u32; let u37 := R.transF2 u34 u21; let u38 := of_f (fun u_h => c4235 u35 u22 u_h); let u39 := of_f (fun u_h => c4219 u_h u36 u37); R.transC u39 u38 u0
  have c4276 : R.eq 9 16 = false → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4000; let u2 := hm4008; let u3 := hm4024; let u4 := hm4049; let u5 := hm4053; let u6 := hm4056; let u7 := hm4064; let u8 := hm4068; let u9 := hm4072; let u10 := hm4086; let u11 := hm4099; let u12 := hm4125; let u13 := hm4136; let u14 := hm4137; let u15 := hm4165; let u16 := hm4170; let u17 := of_f (fun u_h => c4186 a0 a1 u_h); let u18 := R.symm 14 4 (r4_1 hr4017 (R.symmF u7) a1 (R.symmF u4) a0 u3); let u19 := R.transF2 (R.symm 9 20 u17) (R.symmF u0); let u20 := R.transF2 (R.symm 9 20 u17) (R.symmF u8); let u21 := R.transF2 (R.symm 9 20 u17) (R.symmF u6); let u22 := R.transF2 (R.symm 4 14 u18) (R.symmF u9); let u23 := r4_4 hr3993 u10 u21 a0 (R.symmF u13) u1; let u24 := R.transF1 u23 u16; let u25 := R.transF2 (R.symm 13 16 u23) u5; let u26 := R.transF1 (R.symm 13 16 u23) u2; let u27 := of_f (fun u_h => c4249 u_h u24 u19); let u28 := R.symm 19 12 (r4_2 hr4034 (R.symmF u12) (R.symmF u25) u10 u20 (R.symmF u11)); let u29 := of_f (fun u_h => c4270 u22 u26 u_h); let u30 := R.transF2 (R.symm 0 9 u27) u12; let u31 := R.transF1 (R.symm 12 19 u28) u14; let u32 := R.transF1 u29 u16; c4244 u32 u30 u31
  have c4277 : R.eq 14 16 = false → False := fun a0 => let u0 := of_f (fun u_h => c4276 u_h a0); c4275 u0 a0
  exact let u0 := hm4000; let u1 := hm4002; let u2 := hm4024; let u3 := hm4037; let u4 := hm4053; let u5 := hm4056; let u6 := hm4064; let u7 := hm4077; let u8 := hm4086; let u9 := hm4114; let u10 := hm4120; let u11 := hm4125; let u12 := hm4136; let u13 := hm4166; let u14 := of_t (fun u_h => c4273 u_h); let u15 := of_f (fun u_h => c4277 u_h); let u16 := R.transF1 (R.symm 14 16 u15) u1; let u17 := R.transF2 (R.symm 14 16 u15) u7; let u18 := R.transF1 u15 u2; let u19 := R.transF1 (R.symm 14 16 u15) u13; let u20 := R.transF1 (R.symm 14 16 u15) u6; let u21 := of_f (fun u_h => c4187 u20 u19 u_h); let u22 := r4_1 hr3993 u8 u20 (R.symmF u12) u19 u0; let u23 := R.transF1 u21 u10; let u24 := R.transF2 (R.symm 9 11 u22) u5; let u25 := of_f (fun u_h => c4185 u23 u_h u17); let u26 := of_f (fun u_h => c4205 u18 u_h u24); let u27 := R.transF1 u25 u3; let u28 := R.transF2 (R.symm 4 20 u26) (R.symmF u14); c4183 u27 u16 u28

theorem bad24_28 : ¬ PathGood 2 4 (codeToTourney 7 73762) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 73762 c
  have hm4006 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4114 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4152 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4003 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4010 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm4151 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm4001 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4076 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4181 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4066 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hm4097 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4139 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4050 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4065 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4069 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4130 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4138 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4153 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm4085 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4004 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4041 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4002 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4040 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4064 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4081 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4084 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4086 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4088 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4111 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4116 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4124 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4168 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4182 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4144 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4129 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4051 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4166 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm4032 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4034 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4037 : R.eq 16 17 = false := hm2_of hnomono 1 6 2 rfl
  have hm4079 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4118 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hr4030 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 1 = false → R.eq 7 0 = false → R.eq 7 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 4 1 0 2 rfl
  have hr4055 : R.eq 5 13 = false → R.eq 5 11 = false → R.eq 5 16 = false → R.eq 13 11 = false → R.eq 13 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 2 3 5 1 6 rfl
  have hr4067 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 1 6 5 4 3 rfl
  have hr4070 : R.eq 16 19 = false → R.eq 16 9 = false → R.eq 16 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 1 6 4 3 5 rfl
  have hr4073 : R.eq 8 2 = false → R.eq 8 16 = false → R.eq 8 20 = false → R.eq 2 16 = false → R.eq 2 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 4 2 1 6 5 rfl
  have hr4104 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 5 1 0 2 rfl
  have hr4106 : R.eq 2 16 = false → R.eq 2 20 = false → R.eq 2 14 = false → R.eq 16 20 = false → R.eq 16 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 2 1 6 5 4 rfl
  have hr4120 : R.eq 10 1 = false → R.eq 10 2 = false → R.eq 10 16 = false → R.eq 1 2 = false → R.eq 1 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 5 0 2 1 6 rfl
  have hr4123 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 16 = false → R.eq 8 2 = false → R.eq 8 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 5 4 2 1 6 rfl
  have hr4133 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 5 4 0 2 rfl
  have hr4134 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 1 6 5 4 0 rfl
  have hr4149 : R.eq 1 2 = false → R.eq 1 16 = false → R.eq 1 19 = false → R.eq 2 16 = false → R.eq 2 19 = false → R.eq 16 19 = false → False := hr4_of hnorain 0 2 1 6 4 rfl
  have hr4082 : R.eq 9 13 = false → R.eq 9 12 = false → R.eq 9 2 = false → R.eq 13 12 = false → R.eq 13 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 4 3 5 2 1 rfl
  have hr4177 : R.eq 16 18 = false → R.eq 16 13 = false → R.eq 16 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 1 6 3 5 4 rfl
  have hr4058 : R.eq 3 1 = false → R.eq 3 2 = false → R.eq 3 16 = false → R.eq 1 2 = false → R.eq 1 16 = false → R.eq 2 16 = false → False := hr4_of hnorain 3 0 2 1 6 rfl
  have hr4184 : R.eq 11 16 = false → R.eq 11 19 = false → R.eq 11 8 = false → R.eq 16 19 = false → R.eq 16 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 1 6 4 2 rfl
  have hr4028 : R.eq 14 7 = false → R.eq 14 16 = false → R.eq 14 17 = false → R.eq 7 16 = false → R.eq 7 17 = false → R.eq 16 17 = false → False := hr4_of hnorain 5 4 1 6 2 rfl
  have hr4019 : R.eq 16 17 = false → R.eq 16 5 = false → R.eq 16 3 = false → R.eq 17 5 = false → R.eq 17 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 1 6 2 3 0 rfl
  have c4191 : R.eq 0 14 = false → R.eq 1 7 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4114; let u2 := hm4152; hr4030 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4199 : R.eq 5 11 = false → R.eq 5 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4010; let u2 := hm4151; hr4055 u1 a0 a1 (R.symmF u2) a2 u0
  have c4206 : R.eq 9 16 = false → R.eq 14 16 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4076; let u2 := hm4181; hr4067 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4208 : R.eq 9 16 = false → R.eq 13 16 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4066; let u1 := hm4097; let u2 := hm4139; hr4070 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4211 : R.eq 2 20 = false → R.eq 8 16 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4065; let u2 := hm4181; hr4073 (R.symmF u0) a1 a2 u1 a0 u2
  have c4229 : R.eq 0 20 = false → R.eq 1 11 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4069; let u1 := hm4114; let u2 := hm4130; hr4104 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4231 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4065; let u2 := hm4181; hr4106 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4241 : R.eq 1 16 = false → R.eq 2 10 = false → R.eq 10 16 = false → False := fun a0 a1 a2 => let u0 := hm4065; let u1 := hm4138; let u2 := hm4153; hr4120 (R.symmF u2) (R.symmF a1) a2 u1 a0 u0
  have c4244 : R.eq 2 14 = false → R.eq 8 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4065; let u2 := hm4085; hr4123 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c4251 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4004; let u2 := hm4041; hr4133 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4252 : R.eq 6 16 = false → R.eq 6 20 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4004; let u2 := hm4181; hr4134 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4263 : R.eq 1 16 = false → R.eq 1 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4065; let u1 := hm4066; let u2 := hm4138; hr4149 u2 a0 a1 u0 a2 u1
  have c4269 : R.eq 8 16 = false → R.eq 14 16 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4003; let u2 := hm4040; let u3 := hm4064; let u4 := hm4065; let u5 := hm4076; let u6 := hm4081; let u7 := hm4084; let u8 := hm4086; let u9 := hm4088; let u10 := hm4097; let u11 := hm4111; let u12 := hm4114; let u13 := hm4116; let u14 := hm4124; let u15 := hm4130; let u16 := hm4138; let u17 := hm4153; let u18 := hm4168; let u19 := hm4181; let u20 := hm4182; let u21 := of_f (fun u_h => c4211 u_h a0 a2); let u22 := of_f (fun u_h => c4244 u_h a0 a1); let u23 := R.transF1 (R.symm 2 20 u21) u7; let u24 := R.transF1 (R.symm 2 20 u21) u16; let u25 := R.transF2 (R.symm 2 20 u21) (R.symmF u0); let u26 := R.transF2 (R.symm 2 14 u22) (R.symmF u20); let u27 := R.transF2 (R.symm 2 14 u22) (R.symmF u5); let u28 := of_f (fun u_h => c4229 u23 u_h u24); let u29 := r4_1 hr4082 u10 (R.symmF u27) (R.symmF u11) (R.symmF u26) (R.symmF u13); let u30 := R.transF2 (R.symm 1 11 u28) u1; let u31 := R.transF2 (R.symm 9 12 u29) u6; let u32 := of_f (fun u_h => c4241 u30 u25 u_h); let u33 := of_f (fun u_h => c4206 u_h a1 u31); let u34 := R.transF1 (R.symm 10 16 u32) (R.symmF u2); let u35 := R.transF1 (R.symm 9 16 u33) u8; let u36 := R.symm 18 14 (r4_4 hr4177 u9 (R.symmF u34) (R.symmF a1) (R.symmF u14) u20); let u37 := R.symm 3 2 (r4_1 hr4058 (R.symmF u18) u35 u16 u30 u4); let u38 := R.trans 2 14 18 u22 u36; R.transC (R.symm 2 3 u37) u38 u3
  have c4285 : R.eq 13 16 = false → R.eq 14 16 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4124; let u2 := hm4182; hr4177 u0 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u2
  have c4290 : R.eq 8 11 = false → R.eq 11 19 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4066; let u2 := hm4144; hr4184 u0 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u2)
  have c4294 : R.eq 14 16 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4003; let u1 := hm4084; let u2 := hm4085; let u3 := hm4114; let u4 := hm4129; let u5 := hm4130; let u6 := hm4138; let u7 := hm4144; let u8 := hm4181; let u9 := R.transF1 (R.symm 14 16 a0) u2; let u10 := R.transF1 (R.symm 19 20 a1) u4; let u11 := R.transF1 (R.symm 19 20 a1) u7; let u12 := of_f (fun u_h => c4211 u_h u9 u11); let u13 := R.transF1 (R.symm 2 20 u12) u1; let u14 := R.transF1 (R.symm 2 20 u12) u6; let u15 := of_f (fun u_h => c4229 u13 u_h u14); let u16 := R.transF2 (R.symm 1 11 u15) u0; let u17 := R.transF1 a0 u16; c4251 u17 u14 u10
  have c4295 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4041; let u1 := hm4051; let u2 := hm4064; let u3 := hm4065; let u4 := hm4076; let u5 := hm4084; let u6 := hm4086; let u7 := hm4097; let u8 := hm4114; let u9 := hm4129; let u10 := hm4130; let u11 := hm4138; let u12 := hm4139; let u13 := hm4144; let u14 := hm4151; let u15 := hm4166; let u16 := hm4168; let u17 := hm4181; let u18 := hm4182; let u19 := of_t (fun u_h => c4294 u_h a0); let u20 := R.transF1 (R.symm 19 20 a0) u9; let u21 := R.transF1 (R.symm 19 20 a0) u12; let u22 := of_f (fun u_h => c4206 u_h u19 u21); let u23 := R.transF1 (R.symm 9 16 u22) u6; let u24 := R.transF1 (R.symm 19 20 a0) u13; let u25 := of_f (fun u_h => c4252 u_h u20 u19); let u26 := R.transF1 (R.symm 9 16 u22) (R.symmF u7); let u27 := of_f (fun u_h => c4285 u26 u19 u_h); let u28 := of_f (fun u_h => c4269 u_h u19 u24); let u29 := R.transF1 (R.symm 8 16 u28) u1; let u30 := of_f (fun u_h => c4199 u_h u29 u26); let u31 := R.transF1 (R.symm 5 11 u30) u15; let u32 := R.transF1 (R.symm 6 16 u25) u0; let u33 := R.symm 3 2 (r4_1 hr4058 (R.symmF u16) u23 u11 u32 u3); let u34 := R.transF2 (R.symm 2 3 u33) u2; let u35 := R.transF1 u27 u34; let u36 := of_f (fun u_h => c4231 u35 u_h u19); let u37 := R.transF1 (R.symm 2 20 u36) u5; let u38 := R.transF1 (R.symm 2 20 u36) u11; c4229 u37 u31 u38
  have c4296 : R.eq 2 20 = true → R.eq 11 19 = false → False := fun a0 a1 => let u0 := hm4003; let u1 := hm4084; let u2 := hm4114; let u3 := hm4130; let u4 := hm4138; let u5 := of_t (fun u_h => c4295 u_h); let u6 := R.transF1 (R.symm 2 20 a0) u1; let u7 := R.transF1 (R.symm 2 20 a0) u4; let u8 := of_f (fun u_h => c4229 u6 u_h u7); let u9 := R.transF2 (R.symm 1 11 u8) u0; let u10 := R.transF2 (R.symm 1 11 u8) a1; let u11 := R.transF2 (R.symm 2 20 a0) (R.symmF u5); c4263 u9 u10 u11
  have c4297 : R.eq 2 14 = true → R.eq 5 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4034; let u2 := hm4037; let u3 := hm4076; let u4 := hm4079; let u5 := hm4081; let u6 := hm4084; let u7 := hm4086; let u8 := hm4097; let u9 := hm4111; let u10 := hm4114; let u11 := hm4116; let u12 := hm4118; let u13 := hm4138; let u14 := hm4152; let u15 := hm4168; let u16 := hm4181; let u17 := hm4182; let u18 := R.transF1 (R.symm 2 14 a0) u6; let u19 := R.transF1 (R.symm 2 14 a0) u13; let u20 := R.transF2 (R.symm 2 14 a0) (R.symmF u17); let u21 := R.transF2 (R.symm 2 14 a0) (R.symmF u3); let u22 := R.transF2 a0 u0; let u23 := of_f (fun u_h => c4191 u18 u_h u19); let u24 := r4_1 hr4082 u8 (R.symmF u21) (R.symmF u9) (R.symmF u20) (R.symmF u11); let u25 := r4_4 hr4028 (R.symmF u14) a2 u22 u4 u2; let u26 := R.transF1 (R.symm 1 7 u23) (R.symmF u15); let u27 := R.transF2 (R.symm 9 12 u24) u5; let u28 := R.transF1 (R.symm 7 17 u25) u26; let u29 := of_f (fun u_h => c4206 u_h a2 u27); let u30 := R.symm 16 3 (r4_2 hr4019 u2 (R.symmF a1) (R.symmF u1) (R.symmF u28) (R.symmF u12)); R.transC u30 (R.symm 9 16 u29) u7
  have c4298 : R.eq 5 16 = false → R.eq 14 16 = false → False := fun a0 a1 => let u0 := hm4002; let u1 := hm4003; let u2 := hm4040; let u3 := hm4084; let u4 := hm4114; let u5 := hm4130; let u6 := hm4138; let u7 := hm4151; let u8 := hm4153; let u9 := hm4166; let u10 := hm4181; let u11 := of_t (fun u_h => c4297 u_h a0 a1); let u12 := of_f (fun u_h => c4231 u11 u_h a1); let u13 := R.transF1 (R.symm 2 20 u12) u3; let u14 := R.transF1 (R.symm 2 20 u12) u6; let u15 := R.transF2 (R.symm 2 20 u12) (R.symmF u0); let u16 := of_f (fun u_h => c4229 u13 u_h u14); let u17 := R.transF2 (R.symm 1 11 u16) u1; let u18 := R.transF1 (R.symm 1 11 u16) (R.symmF u9); let u19 := of_f (fun u_h => c4241 u17 u15 u_h); let u20 := of_f (fun u_h => c4199 u18 a0 u_h); R.transC u19 (R.symm 13 16 u20) u2
  have c4299 : R.eq 14 16 = false → False := fun a0 => let u0 := hm4010; let u1 := hm4051; let u2 := hm4064; let u3 := hm4065; let u4 := hm4118; let u5 := hm4138; let u6 := hm4166; let u7 := hm4168; let u8 := hm4182; let u9 := of_f (fun u_h => c4298 u_h a0); let u10 := R.transF1 (R.symm 5 16 u9) u6; let u11 := R.transF1 (R.symm 5 16 u9) u4; let u12 := R.transF1 (R.symm 5 16 u9) (R.symmF u1); let u13 := R.transF1 (R.symm 5 16 u9) (R.symmF u0); let u14 := R.symm 3 2 (r4_1 hr4058 (R.symmF u7) u11 u5 u10 u3); let u15 := of_f (fun u_h => c4244 u_h u12 a0); let u16 := of_f (fun u_h => c4285 u13 a0 u_h); let u17 := R.transF2 (R.symm 2 3 u14) u2; R.transC u15 u16 u17
  exact let u0 := hm4069; let u1 := hm4076; let u2 := hm4085; let u3 := hm4097; let u4 := hm4139; let u5 := hm4151; let u6 := hm4181; let u7 := hm4182; let u8 := of_f (fun u_h => c4299 u_h); let u9 := R.transF1 (R.symm 14 16 u8) u7; let u10 := R.transF1 (R.symm 14 16 u8) u2; let u11 := R.transF1 (R.symm 14 16 u8) u1; let u12 := of_f (fun u_h => c4208 u11 u9 u_h); let u13 := R.transF1 (R.symm 13 19 u12) u5; let u14 := of_f (fun u_h => c4290 u_h u13 u10); let u15 := of_t (fun u_h => c4296 u_h u13); let u16 := R.transF2 (R.symm 8 11 u14) u0; c4211 u15 u10 u16

theorem bad24_29 : ¬ PathGood 2 4 (codeToTourney 7 73824) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 73824 c
  have hm4043 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4105 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4151 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4000 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4082 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4198 : R.eq 16 20 = false := hm2_of hnomono 1 6 5 rfl
  have hm4067 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4156 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4001 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4029 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm4124 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4041 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4090 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4058 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4094 : R.eq 16 18 = false := hm2_of hnomono 1 6 3 rfl
  have hm4140 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4028 : R.eq 4 16 = false := hm2_of hnomono 3 1 6 rfl
  have hm4107 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4009 : R.eq 5 13 = false := hm2_of hnomono 2 3 5 rfl
  have hm4032 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4035 : R.eq 16 17 = false := hm2_of hnomono 1 6 2 rfl
  have hm4092 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4201 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4059 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4002 : R.eq 11 16 = false := hm2_of hnomono 5 1 6 rfl
  have hm4036 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4053 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4069 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4074 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4133 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4146 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4157 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4165 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm4169 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm4187 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4012 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4045 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4084 : R.eq 7 16 = false := hm2_of hnomono 4 1 6 rfl
  have hm4158 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4168 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4070 : R.eq 2 16 = false := hm2_of hnomono 2 1 6 rfl
  have hm4086 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4130 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4166 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4071 : R.eq 16 19 = false := hm2_of hnomono 1 6 4 rfl
  have hr4061 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 10 = false → R.eq 9 13 = false → R.eq 9 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 6 4 3 5 0 rfl
  have hr4072 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 1 6 5 4 3 rfl
  have hr4073 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr4079 : R.eq 20 10 = false → R.eq 20 6 = false → R.eq 20 8 = false → R.eq 10 6 = false → R.eq 10 8 = false → R.eq 6 8 = false → False := hr4_of hnorain 6 5 0 4 2 rfl
  have hr4088 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4103 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4106 : R.eq 10 6 = false → R.eq 10 8 = false → R.eq 10 2 = false → R.eq 6 8 = false → R.eq 6 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 5 0 4 2 1 rfl
  have hr4122 : R.eq 16 18 = false → R.eq 16 13 = false → R.eq 16 10 = false → R.eq 18 13 = false → R.eq 18 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 1 6 3 5 0 rfl
  have hr4145 : R.eq 5 4 = false → R.eq 5 16 = false → R.eq 5 20 = false → R.eq 4 16 = false → R.eq 4 20 = false → R.eq 16 20 = false → False := hr4_of hnorain 2 3 1 6 5 rfl
  have hr4153 : R.eq 16 17 = false → R.eq 16 5 = false → R.eq 16 13 = false → R.eq 17 5 = false → R.eq 17 13 = false → R.eq 5 13 = false → False := hr4_of hnorain 1 6 2 3 5 rfl
  have hr4161 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 4 3 1 0 rfl
  have hr4171 : R.eq 16 20 = false → R.eq 16 14 = false → R.eq 16 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 1 6 5 4 2 rfl
  have hr4186 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 3 = false → R.eq 14 9 = false → R.eq 14 3 = false → R.eq 9 3 = false → False := hr4_of hnorain 6 5 4 3 0 rfl
  have hr4193 : R.eq 16 18 = false → R.eq 16 13 = false → R.eq 16 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 1 6 3 5 4 rfl
  have hr4206 : R.eq 8 5 = false → R.eq 8 4 = false → R.eq 8 16 = false → R.eq 5 4 = false → R.eq 5 16 = false → R.eq 4 16 = false → False := hr4_of hnorain 4 2 3 1 6 rfl
  have hr3995 : R.eq 9 13 = false → R.eq 9 11 = false → R.eq 9 16 = false → R.eq 13 11 = false → R.eq 13 16 = false → R.eq 11 16 = false → False := hr4_of hnorain 4 3 5 1 6 rfl
  have hr4049 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 6 = false → R.eq 11 0 = false → R.eq 11 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 6 5 1 0 4 rfl
  have hr4007 : R.eq 16 18 = false → R.eq 16 3 = false → R.eq 16 6 = false → R.eq 18 3 = false → R.eq 18 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 1 6 3 0 4 rfl
  have hr3998 : R.eq 3 6 = false → R.eq 3 7 = false → R.eq 3 16 = false → R.eq 6 7 = false → R.eq 6 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 3 0 4 1 6 rfl
  have hr4083 : R.eq 13 14 = false → R.eq 13 7 = false → R.eq 13 16 = false → R.eq 14 7 = false → R.eq 14 16 = false → R.eq 7 16 = false → False := hr4_of hnorain 3 5 4 1 6 rfl
  have hr4044 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 6 = false → R.eq 12 1 = false → R.eq 12 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 6 5 2 0 4 rfl
  have c4213 : R.eq 9 10 = false → R.eq 10 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4043; let u1 := hm4105; let u2 := hm4151; hr4061 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4219 : R.eq 9 16 = false → R.eq 14 16 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4082; let u2 := hm4198; hr4072 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4220 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4067; let u1 := hm4082; let u2 := hm4156; hr4073 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4224 : R.eq 6 20 = false → R.eq 8 10 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4029; let u2 := hm4124; hr4079 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4227 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4041; let u2 := hm4090; hr4088 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4238 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4067; let u2 := hm4082; hr4103 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4240 : R.eq 2 6 = false → R.eq 2 10 = false → R.eq 8 10 = false → False := fun a0 a1 a2 => let u0 := hm4029; let u1 := hm4058; let u2 := hm4124; hr4106 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u1)
  have c4253 : R.eq 10 16 = false → R.eq 10 18 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4043; let u1 := hm4094; let u2 := hm4140; hr4122 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4270 : R.eq 4 20 = false → R.eq 5 16 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4107; let u2 := hm4198; hr4145 (R.symmF u1) a1 a2 u0 a0 u2
  have c4276 : R.eq 5 16 = false → R.eq 13 16 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4032; let u2 := hm4035; hr4153 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c4281 : R.eq 0 9 = false → R.eq 0 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4067; let u1 := hm4151; let u2 := hm4156; hr4161 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4287 : R.eq 8 16 = false → R.eq 14 16 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4090; let u2 := hm4198; hr4171 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4301 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4082; let u2 := hm4092; hr4186 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4307 : R.eq 13 16 = false → R.eq 14 16 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4094; let u1 := hm4140; let u2 := hm4201; hr4193 u0 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u2
  have c4318 : R.eq 4 8 = false → R.eq 5 16 = false → R.eq 8 16 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4059; let u2 := hm4107; hr4206 (R.symmF u1) (R.symmF a0) a2 (R.symmF u2) a1 u0
  have c4320 : R.eq 14 16 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4002; let u1 := hm4028; let u2 := hm4036; let u3 := hm4053; let u4 := hm4069; let u5 := hm4074; let u6 := hm4082; let u7 := hm4090; let u8 := hm4094; let u9 := hm4105; let u10 := hm4133; let u11 := hm4146; let u12 := hm4151; let u13 := hm4156; let u14 := hm4157; let u15 := hm4165; let u16 := hm4169; let u17 := hm4187; let u18 := hm4201; let u19 := R.transF1 (R.symm 14 16 a0) u18; let u20 := R.transF1 a0 u1; let u21 := R.transF1 (R.symm 14 16 a0) u6; let u22 := R.transF1 (R.symm 19 20 a1) u12; let u23 := R.transF1 (R.symm 19 20 a1) u14; let u24 := of_f (fun u_h => c4238 u20 u_h u22); let u25 := r4_1 hr3995 u9 u21 (R.symmF u15) u19 u0; let u26 := R.transF1 u25 u11; let u27 := of_f (fun u_h => c4220 u26 u_h u20); let u28 := R.transF1 (R.symm 14 16 a0) u7; let u29 := R.transF1 (R.symm 4 20 u24) u13; let u30 := R.transF2 (R.symm 4 20 u24) (R.symmF u23); let u31 := R.transF1 (R.symm 9 11 u25) u16; let u32 := R.transF1 (R.symm 0 14 u27) (R.symmF u17); let u33 := of_f (fun u_h => c4318 u30 u_h u28); let u34 := R.symm 20 6 (r4_2 hr4049 (R.symmF u5) (R.symmF u29) (R.symmF u11) (R.symmF u31) u17); let u35 := R.trans 4 20 6 u24 (R.symm 6 20 u34); let u36 := R.transF2 u35 u3; let u37 := R.transF1 (R.symm 14 16 a0) u32; let u38 := R.symm 16 3 (r4_1 hr4007 u8 (R.symmF u37) (R.symmF u4) (R.symmF u36) u2); R.transC u38 (R.symm 5 16 u33) u10
  have c4321 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4012; let u1 := hm4036; let u2 := hm4045; let u3 := hm4059; let u4 := hm4069; let u5 := hm4082; let u6 := hm4084; let u7 := hm4090; let u8 := hm4092; let u9 := hm4094; let u10 := hm4105; let u11 := hm4151; let u12 := hm4157; let u13 := hm4158; let u14 := hm4168; let u15 := hm4169; let u16 := hm4198; let u17 := hm4201; let u18 := of_t (fun u_h => c4320 u_h a0); let u19 := R.transF1 (R.symm 19 20 a0) u11; let u20 := of_f (fun u_h => c4219 u_h u18 u19); let u21 := R.transF1 (R.symm 9 16 u20) u8; let u22 := R.transF1 (R.symm 9 16 u20) u15; let u23 := R.transF1 (R.symm 9 16 u20) (R.symmF u10); let u24 := R.symm 18 6 (r4_4 hr4007 u9 (R.symmF u21) (R.symmF u22) (R.symmF u4) u1); let u25 := r4_1 hr3998 u1 u21 u13 u22 u6; let u26 := of_f (fun u_h => c4307 u23 u18 u_h); let u27 := R.symm 13 7 (r4_1 hr4083 u17 u23 (R.symmF u14) u18 u6); let u28 := R.transF1 (R.symm 6 18 u24) u2; let u29 := R.transF2 (R.symm 3 7 u25) u14; let u30 := R.transF1 u26 u28; let u31 := of_f (fun u_h => c4301 u29 u_h u19); let u32 := R.trans 7 3 20 (R.symm 3 7 u25) u31; let u33 := R.trans 13 7 20 (R.symm 7 13 u27) u32; let u34 := R.transF1 (R.symm 19 20 a0) u12; let u35 := of_f (fun u_h => c4227 u30 u_h u34); let u36 := of_f (fun u_h => c4287 u_h u18 u34); let u37 := R.transF1 (R.symm 1 20 u35) (R.symmF u0); let u38 := R.transF1 (R.symm 8 16 u36) u3; let u39 := R.transF2 (R.symm 13 20 u33) (R.symmF u37); c4276 u38 u23 u39
  have c4322 : R.eq 8 20 = false → R.eq 1 14 = false → R.eq 3 16 = false → R.eq 3 20 = true → R.eq 14 16 = false → False := fun a0 a1 a2 a3 a4 => let u0 := hm4012; let u1 := hm4036; let u2 := hm4059; let u3 := hm4082; let u4 := hm4084; let u5 := hm4090; let u6 := hm4092; let u7 := hm4105; let u8 := hm4158; let u9 := hm4168; let u10 := hm4169; let u11 := hm4198; let u12 := hm4201; let u13 := of_f (fun u_h => c4227 a1 u_h a0); let u14 := of_f (fun u_h => c4287 u_h a4 a0); let u15 := R.transF1 (R.symm 3 20 a3) (R.symmF u6); let u16 := of_f (fun u_h => c4219 u_h a4 u15); let u17 := R.transF1 (R.symm 9 16 u16) u10; let u18 := R.transF1 (R.symm 9 16 u16) (R.symmF u7); let u19 := r4_1 hr3998 u1 a2 u8 u17 u4; let u20 := R.trans 7 3 20 (R.symm 3 7 u19) a3; let u21 := R.transF1 (R.symm 1 20 u13) (R.symmF u0); let u22 := R.transF1 (R.symm 8 16 u14) u2; let u23 := R.symm 13 7 (r4_1 hr4083 u12 u18 (R.symmF u9) a4 u4); let u24 := R.trans 13 7 20 (R.symm 7 13 u23) u20; let u25 := R.transF2 (R.symm 13 20 u24) (R.symmF u21); c4276 u22 u18 u25
  have c4323 : R.eq 14 16 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4001; let u1 := hm4029; let u2 := hm4036; let u3 := hm4041; let u4 := hm4045; let u5 := hm4053; let u6 := hm4069; let u7 := hm4070; let u8 := hm4082; let u9 := hm4084; let u10 := hm4086; let u11 := hm4092; let u12 := hm4094; let u13 := hm4105; let u14 := hm4124; let u15 := hm4130; let u16 := hm4140; let u17 := hm4158; let u18 := hm4166; let u19 := hm4168; let u20 := hm4169; let u21 := hm4198; let u22 := hm4201; let u23 := of_f (fun u_h => c4219 u_h a0 a1); let u24 := R.transF1 (R.symm 9 16 u23) u11; let u25 := R.transF1 (R.symm 9 16 u23) u20; let u26 := R.transF1 (R.symm 9 16 u23) (R.symmF u13); let u27 := r4_1 hr3998 u2 u24 u17 u25 u9; let u28 := R.symm 18 6 (r4_4 hr4007 u12 (R.symmF u24) (R.symmF u25) (R.symmF u6) u2); let u29 := of_f (fun u_h => c4307 u26 a0 u_h); let u30 := R.transF2 (R.symm 3 7 u27) u19; let u31 := R.transF1 (R.symm 6 18 u28) u4; let u32 := R.transF1 (R.symm 6 18 u28) (R.symmF u1); let u33 := R.transF1 u28 u5; let u34 := R.transF1 u29 u31; let u35 := R.transF1 u29 u5; let u36 := of_f (fun u_h => c4238 u35 u_h a1); let u37 := of_f (fun u_h => c4301 u30 u_h a1); let u38 := of_f (fun u_h => c4253 u_h u32 u26); let u39 := R.transF1 (R.symm 4 20 u36) (R.symmF u33); let u40 := of_f (fun u_h => c4322 u_h u34 u24 u37 a0); let u41 := R.transF1 u38 u7; let u42 := R.transF1 (R.symm 8 20 u40) u3; let u43 := R.transF2 (R.symm 8 20 u40) (R.symmF u0); let u44 := of_f (fun u_h => c4240 u_h u41 u43); let u45 := R.symm 12 6 (r4_4 hr4044 (R.symmF u10) (R.symmF u42) (R.symmF u39) (R.symmF u18) u4); R.transC u44 u45 u15
  have c4324 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4002; let u1 := hm4028; let u2 := hm4071; let u3 := hm4082; let u4 := hm4105; let u5 := hm4146; let u6 := hm4156; let u7 := hm4165; let u8 := hm4201; let u9 := of_t (fun u_h => c4321 u_h); let u10 := of_f (fun u_h => c4323 u_h a0); let u11 := R.transF2 (R.symm 14 16 u10) u2; let u12 := R.transF1 (R.symm 14 16 u10) u8; let u13 := R.transF1 u10 u1; let u14 := R.transF1 (R.symm 14 16 u10) u3; let u15 := r4_1 hr3995 u4 u14 (R.symmF u7) u12 u0; let u16 := of_f (fun u_h => c4238 u13 u_h a0); let u17 := R.transF1 u15 u5; let u18 := R.transF2 (R.symm 4 20 u16) (R.symmF u9); let u19 := of_f (fun u_h => c4220 u17 u_h u13); let u20 := of_f (fun u_h => c4281 u17 u_h u18); R.transC (R.symm 0 14 u19) u20 u11
  exact let u0 := hm4001; let u1 := hm4002; let u2 := hm4009; let u3 := hm4059; let u4 := hm4067; let u5 := hm4071; let u6 := hm4074; let u7 := hm4105; let u8 := hm4124; let u9 := hm4151; let u10 := hm4157; let u11 := hm4165; let u12 := hm4169; let u13 := hm4198; let u14 := of_f (fun u_h => c4324 u_h); let u15 := R.transF1 (R.symm 9 20 u14) u12; let u16 := R.transF2 (R.symm 9 20 u14) (R.symmF u0); let u17 := R.transF1 (R.symm 9 20 u14) u4; let u18 := R.transF2 (R.symm 9 20 u14) (R.symmF u13); let u19 := R.transF2 (R.symm 9 20 u14) (R.symmF u6); let u20 := r4_4 hr3995 u7 u19 u18 (R.symmF u11) u1; let u21 := R.transF2 (R.symm 13 16 u20) u5; let u22 := R.transF1 (R.symm 13 16 u20) u2; let u23 := of_f (fun u_h => c4213 u16 u_h u21); let u24 := of_f (fun u_h => c4270 u17 u22 u_h); let u25 := R.transF1 u23 u10; let u26 := R.transF1 (R.symm 5 20 u24) (R.symmF u3); c4224 u15 u25 u26

theorem bad24_30 : ¬ PathGood 2 4 (codeToTourney 7 139269) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 139269 c
  have hm4004 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4024 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4102 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm3995 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4056 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4120 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4013 : R.eq 2 17 = false := hm2_of hnomono 1 2 6 rfl
  have hm4000 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4139 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4008 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4072 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4095 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4033 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4046 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm3993 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4062 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4117 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm4135 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4036 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4081 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4093 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4103 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4050 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4065 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4018 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4051 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4079 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm3996 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4047 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4118 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4019 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4146 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4094 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4075 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4106 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4041 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4055 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4080 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4091 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hr4015 : R.eq 18 4 = false → R.eq 18 2 = false → R.eq 18 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 3 1 2 0 rfl
  have hr4017 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 5 4 1 2 rfl
  have hr4020 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 17 = false → R.eq 7 2 = false → R.eq 7 17 = false → R.eq 2 17 = false → False := hr4_of hnorain 5 4 1 2 6 rfl
  have hr4026 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 5 4 0 1 rfl
  have hr4029 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 1 = false → R.eq 7 2 = false → R.eq 7 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 4 1 2 0 rfl
  have hr4044 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 2 6 4 1 rfl
  have hr4060 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4070 : R.eq 9 13 = false → R.eq 9 11 = false → R.eq 9 2 = false → R.eq 13 11 = false → R.eq 13 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 4 3 5 1 2 rfl
  have hr4071 : R.eq 2 17 = false → R.eq 2 20 = false → R.eq 2 14 = false → R.eq 17 20 = false → R.eq 17 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 1 2 6 5 4 rfl
  have hr4076 : R.eq 8 17 = false → R.eq 8 18 = false → R.eq 8 3 = false → R.eq 17 18 = false → R.eq 17 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 4 2 6 3 0 rfl
  have hr4077 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4083 : R.eq 17 19 = false → R.eq 17 9 = false → R.eq 17 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 2 6 4 3 5 rfl
  have hr4084 : R.eq 0 2 = false → R.eq 0 17 = false → R.eq 0 19 = false → R.eq 2 17 = false → R.eq 2 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 0 1 2 6 4 rfl
  have hr4085 : R.eq 10 0 = false → R.eq 10 2 = false → R.eq 10 17 = false → R.eq 0 2 = false → R.eq 0 17 = false → R.eq 2 17 = false → False := hr4_of hnorain 5 0 1 2 6 rfl
  have hr4097 : R.eq 14 8 = false → R.eq 14 1 = false → R.eq 14 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 5 4 2 0 1 rfl
  have hr4111 : R.eq 0 2 = false → R.eq 0 17 = false → R.eq 0 20 = false → R.eq 2 17 = false → R.eq 2 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 0 1 2 6 5 rfl
  have hr4115 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4127 : R.eq 9 13 = false → R.eq 9 10 = false → R.eq 9 0 = false → R.eq 13 10 = false → R.eq 13 0 = false → R.eq 10 0 = false → False := hr4_of hnorain 4 3 5 0 1 rfl
  have hr4128 : R.eq 13 10 = false → R.eq 13 0 = false → R.eq 13 2 = false → R.eq 10 0 = false → R.eq 10 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 3 5 0 1 2 rfl
  have hr4142 : R.eq 13 14 = false → R.eq 13 8 = false → R.eq 13 17 = false → R.eq 14 8 = false → R.eq 14 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 3 5 4 2 6 rfl
  have hr4022 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 12 = false → R.eq 9 13 = false → R.eq 9 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 6 4 3 5 2 rfl
  have c4151 : R.eq 1 4 = false → R.eq 1 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4024; let u2 := hm4102; hr4015 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4152 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4056; let u2 := hm4120; hr4017 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4153 : R.eq 2 14 = false → R.eq 7 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4056; let u2 := hm4120; hr4020 (R.symmF u2) (R.symmF a0) a2 (R.symmF u1) a1 u0
  have c4156 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4000; let u2 := hm4139; hr4026 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4159 : R.eq 1 7 = false → R.eq 1 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4056; let u2 := hm4102; hr4029 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4169 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4072; let u2 := hm4095; hr4044 u2 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u0)
  have c4177 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4033; let u2 := hm4046; hr4060 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4183 : R.eq 2 9 = false → R.eq 2 13 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm3993; let u1 := hm4062; let u2 := hm4117; hr4070 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4184 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4013; let u2 := hm4135; hr4071 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4187 : R.eq 3 8 = false → R.eq 3 17 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4081; let u2 := hm4093; hr4076 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c4188 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4046; let u2 := hm4135; hr4077 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4190 : R.eq 9 17 = false → R.eq 13 17 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4062; let u1 := hm4072; let u2 := hm4103; hr4083 u1 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u0
  have c4191 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 2 19 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4050; let u2 := hm4072; hr4084 u1 a0 a1 u0 a2 u2
  have c4192 : R.eq 0 17 = false → R.eq 2 10 = false → R.eq 10 17 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4050; let u2 := hm4065; hr4085 (R.symmF u2) (R.symmF a1) a2 u1 a0 u0
  have c4199 : R.eq 0 8 = false → R.eq 0 14 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4051; let u2 := hm4079; hr4097 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4206 : R.eq 0 17 = false → R.eq 0 20 = false → R.eq 10 17 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4013; let u2 := hm4050; let u3 := hm4135; let u4 := r4_4 hr4111 u2 a0 a1 u1 u3; let u5 := R.transF2 (R.symm 2 20 u4) (R.symmF u0); c4192 a0 u5 a2
  have c4210 : R.eq 0 17 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4050; let u2 := hm4135; hr4111 u1 a0 a1 u0 a2 u2
  have c4214 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4079; let u2 := hm4118; hr4115 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4222 : R.eq 0 9 = false → R.eq 0 13 = false → R.eq 9 10 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4062; let u2 := hm4065; hr4127 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4223 : R.eq 0 13 = false → R.eq 2 10 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4050; let u2 := hm4065; hr4128 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4234 : R.eq 8 13 = false → R.eq 13 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4051; let u1 := hm4081; let u2 := hm4146; hr4142 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4241 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4013; let u1 := hm4047; let u2 := hm4050; let u3 := hm4056; let u4 := hm4072; let u5 := hm4094; let u6 := hm4095; let u7 := hm4102; let u8 := hm4118; let u9 := hm4120; let u10 := hm4139; let u11 := R.transF1 a0 u0; let u12 := R.transF1 (R.symm 14 17 a0) u9; let u13 := R.transF1 a1 u1; let u14 := of_f (fun u_h => c4169 u_h u12 u13); let u15 := R.transF2 (R.symm 7 12 u14) u1; let u16 := of_f (fun u_h => c4152 u11 u_h u15); let u17 := R.transF1 (R.symm 2 20 u16) u2; let u18 := R.transF1 (R.symm 2 20 u16) u7; let u19 := of_f (fun u_h => c4214 u_h u17 u18); let u20 := R.transF2 (R.symm 0 12 u19) u6; let u21 := R.transF1 a0 u20; let u22 := R.transF1 (R.symm 19 20 a1) u5; c4156 u21 u17 u22
  have c4242 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4047; let u1 := hm4062; let u2 := hm4075; let u3 := hm4095; let u4 := hm4103; let u5 := hm4106; let u6 := hm4135; let u7 := hm4146; let u8 := of_t (fun u_h => c4241 u_h a0); let u9 := R.transF1 (R.symm 19 20 a0) u4; let u10 := of_f (fun u_h => c4188 u_h u8 u9); let u11 := R.transF1 a0 u0; let u12 := R.transF2 (R.symm 9 17 u10) (R.symmF u3); let u13 := R.transF1 (R.symm 9 17 u10) (R.symmF u1); let u14 := R.symm 19 13 (r4_1 hr4022 (R.symmF u4) (R.symmF u11) u1 u12 (R.symmF u2)); let u15 := of_f (fun u_h => c4234 u_h u13 u8); R.transC u15 u14 u5
  have c4243 : R.eq 2 20 = true → R.eq 12 19 = false → False := fun a0 a1 => let u0 := hm4050; let u1 := hm4095; let u2 := hm4102; let u3 := hm4118; let u4 := of_t (fun u_h => c4242 u_h); let u5 := R.transF1 (R.symm 2 20 a0) u0; let u6 := R.transF1 (R.symm 2 20 a0) u2; let u7 := R.transF2 (R.symm 2 20 a0) (R.symmF u4); let u8 := of_f (fun u_h => c4214 u_h u5 u6); let u9 := R.transF2 (R.symm 0 12 u8) u1; let u10 := R.transF2 (R.symm 0 12 u8) a1; c4191 u9 u10 u7
  have c4246 : R.eq 2 20 = false → R.eq 14 17 = false → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4024; let u2 := hm4041; let u3 := hm4046; let u4 := hm4050; let u5 := hm4055; let u6 := hm4080; let u7 := hm4081; let u8 := hm4093; let u9 := hm4102; let u10 := hm4117; let u11 := hm4135; let u12 := hm4146; let u13 := of_f (fun u_h => c4184 u_h a0 a1); let u14 := R.transF1 (R.symm 2 14 u13) u4; let u15 := R.transF1 (R.symm 2 14 u13) u9; let u16 := R.transF2 (R.symm 2 14 u13) (R.symmF u12); let u17 := R.transF2 (R.symm 2 14 u13) (R.symmF u3); let u18 := R.transF1 (R.symm 2 14 u13) (R.symmF u0); let u19 := of_f (fun u_h => c4199 u_h u14 u15); let u20 := of_f (fun u_h => c4183 u17 u16 u_h); let u21 := R.transF1 (R.symm 0 8 u19) (R.symmF u6); let u22 := R.transF2 (R.symm 0 8 u19) u7; let u23 := R.transF2 (R.symm 9 11 u20) u2; let u24 := of_f (fun u_h => c4210 u22 u_h a0); let u25 := of_f (fun u_h => c4177 u18 u_h u23); let u26 := of_f (fun u_h => c4188 u_h a1 u23); let u27 := R.trans 8 0 20 (R.symm 0 8 u19) u24; let u28 := R.transF1 (R.symm 4 20 u25) (R.symmF u1); let u29 := R.transF1 (R.symm 9 17 u26) u5; let u30 := R.transF2 (R.symm 8 20 u27) (R.symmF u28); c4187 u21 u29 u30
  have c4247 : R.eq 14 17 = false → False := fun a0 => let u0 := hm3995; let u1 := hm3996; let u2 := hm4024; let u3 := hm4033; let u4 := hm4050; let u5 := hm4056; let u6 := hm4075; let u7 := hm4091; let u8 := hm4093; let u9 := hm4095; let u10 := hm4102; let u11 := hm4103; let u12 := hm4118; let u13 := hm4120; let u14 := hm4135; let u15 := of_t (fun u_h => c4242 u_h); let u16 := of_f (fun u_h => c4246 u_h a0); let u17 := of_f (fun u_h => c4243 u16 u_h); let u18 := R.transF1 (R.symm 2 20 u16) u4; let u19 := R.transF1 (R.symm 2 20 u16) u10; let u20 := R.transF2 (R.symm 2 20 u16) (R.symmF u15); let u21 := R.transF2 (R.symm 2 20 u16) (R.symmF u1); let u22 := R.transF2 (R.symm 2 20 u16) (R.symmF u0); let u23 := R.transF1 (R.symm 12 19 u17) u12; let u24 := R.transF1 u17 u11; let u25 := of_f (fun u_h => c4214 u_h u18 u19); let u26 := of_f (fun u_h => c4153 u22 u_h a0); let u27 := of_f (fun u_h => c4159 u_h u23 u20); let u28 := R.transF2 (R.symm 0 12 u25) u6; let u29 := R.transF2 (R.symm 0 12 u25) (R.symmF u24); let u30 := R.transF2 (R.symm 0 12 u25) u9; let u31 := R.transF2 (R.symm 7 17 u26) u8; let u32 := R.transF2 (R.symm 1 7 u27) u31; let u33 := R.trans 1 7 17 u27 u26; let u34 := of_f (fun u_h => c4223 u28 u21 u_h); let u35 := of_f (fun u_h => c4222 u29 u28 u_h); let u36 := of_f (fun u_h => c4206 u30 u18 u_h); let u37 := R.transF2 (R.symm 2 13 u34) u7; let u38 := R.transF1 (R.symm 9 10 u35) u3; let u39 := R.trans 1 17 10 u33 (R.symm 10 17 u36); let u40 := of_f (fun u_h => c4151 u_h u32 u37); R.transC (R.symm 1 4 u40) u39 u38
  exact let u0 := hm4013; let u1 := hm4046; let u2 := hm4047; let u3 := hm4056; let u4 := hm4072; let u5 := hm4075; let u6 := hm4095; let u7 := hm4103; let u8 := hm4120; let u9 := hm4146; let u10 := of_f (fun u_h => c4247 u_h); let u11 := R.transF1 u10 u0; let u12 := R.transF1 (R.symm 14 17 u10) u9; let u13 := R.transF1 (R.symm 14 17 u10) u8; let u14 := R.transF1 (R.symm 14 17 u10) u1; let u15 := of_f (fun u_h => c4190 u14 u12 u_h); let u16 := R.transF1 (R.symm 13 19 u15) u5; let u17 := of_t (fun u_h => c4243 u_h u16); let u18 := of_f (fun u_h => c4169 u_h u13 u16); let u19 := of_f (fun u_h => c4152 u11 u17 u_h); R.transC (R.symm 7 12 u18) u19 u2

theorem bad24_31 : ¬ PathGood 2 4 (codeToTourney 7 139276) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 139276 c
  have hm4038 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4088 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4136 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4009 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4020 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4108 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4002 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4057 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4070 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm3996 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4151 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm4106 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4152 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4166 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4092 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4162 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4003 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4094 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4126 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4065 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4125 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4007 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4033 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4015 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4074 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4109 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4181 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4030 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4112 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hm4124 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4165 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4029 : R.eq 2 17 = false := hm2_of hnomono 1 2 6 rfl
  have hm4036 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4044 : R.eq 4 18 = false := R.symmF (hm2_of hnomono 6 3 1 rfl)
  have hm4077 : R.eq 5 18 = false := R.symmF (hm2_of hnomono 6 3 2 rfl)
  have hm4119 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4123 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4140 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4103 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4071 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4079 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4143 : R.eq 3 13 = false := hm2_of hnomono 0 3 5 rfl
  have hr4050 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 10 = false → R.eq 9 13 = false → R.eq 9 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 6 4 3 5 0 rfl
  have hr4052 : R.eq 19 7 = false → R.eq 19 0 = false → R.eq 19 3 = false → R.eq 7 0 = false → R.eq 7 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 6 4 1 0 3 rfl
  have hr4087 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4097 : R.eq 9 13 = false → R.eq 9 11 = false → R.eq 9 2 = false → R.eq 13 11 = false → R.eq 13 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 4 3 5 1 2 rfl
  have hr4104 : R.eq 9 13 = false → R.eq 9 12 = false → R.eq 9 1 = false → R.eq 13 12 = false → R.eq 13 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 4 3 5 2 0 rfl
  have hr4107 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4129 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4131 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 4 3 2 0 rfl
  have hr4132 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 11 = false → R.eq 9 13 = false → R.eq 9 11 = false → R.eq 13 11 = false → False := hr4_of hnorain 6 4 3 5 1 rfl
  have hr4137 : R.eq 17 20 = false → R.eq 17 10 = false → R.eq 17 3 = false → R.eq 20 10 = false → R.eq 20 3 = false → R.eq 10 3 = false → False := hr4_of hnorain 2 6 5 0 3 rfl
  have hr4147 : R.eq 9 13 = false → R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 12 = false → R.eq 13 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 4 3 5 2 6 rfl
  have hr4149 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 3 = false → R.eq 11 0 = false → R.eq 11 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 6 5 1 0 3 rfl
  have hr4155 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 3 = false → R.eq 14 6 = false → R.eq 14 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 6 5 4 0 3 rfl
  have hr4157 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 5 4 3 1 2 rfl
  have hr4171 : R.eq 13 14 = false → R.eq 13 8 = false → R.eq 13 17 = false → R.eq 14 8 = false → R.eq 14 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 3 5 4 2 6 rfl
  have hr4006 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have hr4110 : R.eq 17 18 = false → R.eq 17 13 = false → R.eq 17 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 2 6 3 5 4 rfl
  have c4202 : R.eq 9 10 = false → R.eq 10 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4038; let u1 := hm4088; let u2 := hm4136; hr4050 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4204 : R.eq 0 19 = false → R.eq 3 7 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4020; let u2 := hm4108; hr4052 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4227 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4057; let u2 := hm4070; hr4087 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4232 : R.eq 2 9 = false → R.eq 2 13 = false → R.eq 9 11 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4088; let u2 := hm4151; hr4097 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4237 : R.eq 1 9 = false → R.eq 1 13 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4106; let u2 := hm4152; hr4104 u0 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4239 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4070; let u2 := hm4166; hr4107 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4251 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4070; let u2 := hm4092; hr4129 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4253 : R.eq 1 9 = false → R.eq 1 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4092; let u1 := hm4136; let u2 := hm4162; hr4131 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4254 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4136; let u2 := hm4151; hr4132 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c4257 : R.eq 3 17 = false → R.eq 3 20 = false → R.eq 10 17 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4094; let u2 := hm4166; hr4137 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4264 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4088; let u1 := hm4106; let u2 := hm4126; hr4147 u0 a0 a1 (R.symmF u1) a2 u2
  have c4266 : R.eq 0 20 = false → R.eq 3 11 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4065; let u1 := hm4108; let u2 := hm4125; hr4149 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4269 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4007; let u2 := hm4033; hr4155 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4271 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4057; let u2 := hm4070; hr4157 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4282 : R.eq 8 13 = false → R.eq 13 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4074; let u1 := hm4109; let u2 := hm4181; hr4171 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4291 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4166; let u2 := of_f (fun u_h => c4251 u_h a0 a2); let u3 := of_f (fun u_h => c4239 a1 u_h a2); R.transC u2 u3 u0
  have c4297 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4030; let u1 := hm4070; let u2 := hm4092; let u3 := hm4112; let u4 := hm4124; let u5 := hm4136; let u6 := hm4152; let u7 := hm4162; let u8 := hm4165; let u9 := hm4181; let u10 := R.transF1 (R.symm 14 17 a0) u9; let u11 := R.transF1 (R.symm 14 17 a0) u1; let u12 := R.transF1 a0 u0; let u13 := R.transF1 (R.symm 19 20 a1) u5; let u14 := of_f (fun u_h => c4291 u_h u11 u13); let u15 := of_f (fun u_h => c4264 u_h u11 u10); let u16 := R.transF1 (R.symm 5 20 u14) u3; let u17 := R.transF1 u15 u6; let u18 := R.symm 14 1 (r4_2 hr4006 (R.symmF u1) (R.symmF u12) (R.symmF u2) (R.symmF u17) (R.symmF u7)); let u19 := R.transF1 (R.symm 19 20 a1) u4; let u20 := R.transF1 (R.symm 1 14 u18) (R.symmF u8); c4269 u20 u16 u19
  have c4298 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4029; let u1 := hm4036; let u2 := hm4044; let u3 := hm4077; let u4 := hm4088; let u5 := hm4106; let u6 := hm4112; let u7 := hm4119; let u8 := hm4123; let u9 := hm4126; let u10 := hm4136; let u11 := hm4140; let u12 := hm4151; let u13 := hm4152; let u14 := hm4165; let u15 := hm4166; let u16 := hm4181; let u17 := of_t (fun u_h => c4297 u_h a0); let u18 := R.transF1 (R.symm 19 20 a0) u10; let u19 := of_f (fun u_h => c4239 u_h u17 u18); let u20 := R.transF1 (R.symm 9 17 u19) (R.symmF u4); let u21 := R.transF1 u19 u0; let u22 := R.transF2 (R.symm 9 17 u19) (R.symmF u9); let u23 := R.symm 18 14 (r4_4 hr4110 u8 (R.symmF u20) (R.symmF u17) (R.symmF u7) u16); let u24 := of_f (fun u_h => c4282 u_h u20 u17); let u25 := R.transF1 u23 u3; let u26 := R.transF1 u23 u2; let u27 := R.transF1 (R.symm 8 13 u24) u1; let u28 := of_f (fun u_h => c4251 u25 u_h u18); let u29 := of_f (fun u_h => c4227 u26 u_h u18); let u30 := of_f (fun u_h => c4271 u21 u_h u26); let u31 := of_f (fun u_h => c4237 u_h u27 u22); let u32 := R.transF1 (R.symm 5 20 u28) u6; let u33 := R.transF1 (R.symm 4 20 u29) u11; let u34 := R.transF2 (R.symm 2 14 u30) (R.symmF u16); let u35 := R.transF1 (R.symm 1 9 u31) (R.symmF u14); let u36 := of_f (fun u_h => c4266 u33 u_h u32); let u37 := of_f (fun u_h => c4232 u21 u34 u_h); R.transC u36 (R.symm 9 11 u37) u35
  have c4299 : R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4029; let u1 := hm4036; let u2 := hm4044; let u3 := hm4077; let u4 := hm4088; let u5 := hm4106; let u6 := hm4112; let u7 := hm4119; let u8 := hm4123; let u9 := hm4126; let u10 := hm4140; let u11 := hm4151; let u12 := hm4152; let u13 := hm4165; let u14 := hm4166; let u15 := hm4181; let u16 := of_f (fun u_h => c4239 u_h a0 a1); let u17 := R.transF1 (R.symm 9 17 u16) (R.symmF u4); let u18 := R.transF1 u16 u0; let u19 := R.transF2 (R.symm 9 17 u16) (R.symmF u9); let u20 := R.symm 18 14 (r4_4 hr4110 u8 (R.symmF u17) (R.symmF a0) (R.symmF u7) u15); let u21 := of_f (fun u_h => c4282 u_h u17 a0); let u22 := R.transF1 u20 u3; let u23 := R.transF1 u20 u2; let u24 := R.transF1 (R.symm 8 13 u21) u1; let u25 := of_f (fun u_h => c4251 u22 u_h a1); let u26 := of_f (fun u_h => c4227 u23 u_h a1); let u27 := of_f (fun u_h => c4271 u18 u_h u23); let u28 := of_f (fun u_h => c4237 u_h u24 u19); let u29 := R.transF1 (R.symm 5 20 u25) u6; let u30 := R.transF1 (R.symm 4 20 u26) u10; let u31 := R.transF2 (R.symm 2 14 u27) (R.symmF u15); let u32 := of_f (fun u_h => c4232 u18 u31 u_h); let u33 := R.transF1 (R.symm 1 9 u28) (R.symmF u13); let u34 := of_f (fun u_h => c4266 u30 u_h u29); R.transC u34 (R.symm 9 11 u32) u33
  have c4300 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4030; let u1 := hm4070; let u2 := hm4092; let u3 := hm4103; let u4 := hm4136; let u5 := hm4152; let u6 := hm4162; let u7 := hm4181; let u8 := of_t (fun u_h => c4298 u_h); let u9 := of_f (fun u_h => c4299 u_h a0); let u10 := R.transF2 (R.symm 14 17 u9) u3; let u11 := R.transF1 (R.symm 14 17 u9) u7; let u12 := R.transF1 (R.symm 14 17 u9) u1; let u13 := of_f (fun u_h => c4264 u_h u12 u11); let u14 := R.transF1 u9 u0; let u15 := of_f (fun u_h => c4291 u_h u12 a0); let u16 := R.transF1 u13 u5; let u17 := R.transF2 (R.symm 5 20 u15) (R.symmF u8); let u18 := R.symm 14 1 (r4_2 hr4006 (R.symmF u1) (R.symmF u14) (R.symmF u2) (R.symmF u16) (R.symmF u6)); let u19 := of_f (fun u_h => c4253 u16 u_h u17); R.transC (R.symm 1 14 u18) u19 u10
  exact let u0 := hm4003; let u1 := hm4029; let u2 := hm4038; let u3 := hm4065; let u4 := hm4071; let u5 := hm4079; let u6 := hm4088; let u7 := hm4094; let u8 := hm4103; let u9 := hm4108; let u10 := hm4125; let u11 := hm4136; let u12 := hm4143; let u13 := hm4151; let u14 := hm4166; let u15 := of_f (fun u_h => c4300 u_h); let u16 := R.transF2 (R.symm 9 20 u15) (R.symmF u14); let u17 := R.transF2 (R.symm 9 20 u15) (R.symmF u0); let u18 := R.transF2 (R.symm 9 20 u15) (R.symmF u4); let u19 := R.transF2 (R.symm 9 20 u15) (R.symmF u3); let u20 := of_f (fun u_h => c4264 u18 u16 u_h); let u21 := R.transF2 (R.symm 13 17 u20) u8; let u22 := R.transF1 (R.symm 13 17 u20) u12; let u23 := R.transF1 (R.symm 13 17 u20) u2; let u24 := R.transF1 u20 u1; let u25 := of_f (fun u_h => c4202 u17 u_h u21); let u26 := of_f (fun u_h => c4254 u19 u_h u21); let u27 := of_f (fun u_h => c4257 u22 u_h u23); let u28 := of_f (fun u_h => c4232 u_h u24 u19); let u29 := R.transF1 (R.symm 10 19 u25) u7; let u30 := R.transF1 (R.symm 11 19 u26) u10; let u31 := R.trans 3 20 9 u27 (R.symm 9 20 u15); let u32 := R.transF1 (R.symm 2 9 u28) (R.symmF u5); let u33 := of_f (fun u_h => c4204 u30 u_h u29); R.transC (R.symm 3 7 u33) u31 u32

theorem bad24_32 : ¬ PathGood 2 4 (codeToTourney 7 139281) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 139281 c
  have hm4020 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4064 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4111 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4039 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4086 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4096 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm3995 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4048 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4145 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4072 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4141 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4127 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hm4077 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4080 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4099 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4019 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4084 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4116 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4006 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4026 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4053 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4161 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4010 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4016 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4025 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4068 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4103 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4128 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4129 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4055 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4085 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4088 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4094 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm4098 : R.eq 4 13 = false := hm2_of hnomono 1 3 5 rfl
  have hm4115 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm3996 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4043 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4049 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4069 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4083 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hr4031 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 10 = false → R.eq 9 13 = false → R.eq 9 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 6 4 3 5 0 rfl
  have hr4081 : R.eq 8 17 = false → R.eq 8 18 = false → R.eq 8 3 = false → R.eq 17 18 = false → R.eq 17 3 = false → R.eq 18 3 = false → False := hr4_of hnorain 4 2 6 3 0 rfl
  have hr4082 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4107 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 4 3 2 0 rfl
  have hr4108 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 11 = false → R.eq 9 13 = false → R.eq 9 11 = false → R.eq 13 11 = false → False := hr4_of hnorain 6 4 3 5 1 rfl
  have hr4119 : R.eq 13 12 = false → R.eq 13 17 = false → R.eq 13 19 = false → R.eq 12 17 = false → R.eq 12 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 3 5 2 6 4 rfl
  have hr4122 : R.eq 9 13 = false → R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 12 = false → R.eq 13 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 4 3 5 2 6 rfl
  have hr4133 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 0 = false → R.eq 8 1 = false → R.eq 8 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 4 2 0 1 rfl
  have hr4154 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 4 = false → R.eq 8 2 = false → R.eq 8 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 4 2 1 3 rfl
  have hr4155 : R.eq 13 14 = false → R.eq 13 8 = false → R.eq 13 17 = false → R.eq 14 8 = false → R.eq 14 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 3 5 4 2 6 rfl
  have hr4002 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have hr4160 : R.eq 7 4 = false → R.eq 7 5 = false → R.eq 7 1 = false → R.eq 4 5 = false → R.eq 4 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 4 1 3 2 0 rfl
  have hr4087 : R.eq 17 18 = false → R.eq 17 13 = false → R.eq 17 14 = false → R.eq 18 13 = false → R.eq 18 14 = false → R.eq 13 14 = false → False := hr4_of hnorain 2 6 3 5 4 rfl
  have hr4023 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 9 = false → R.eq 17 19 = false → R.eq 17 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 2 6 4 3 rfl
  have c4170 : R.eq 9 10 = false → R.eq 10 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4064; let u2 := hm4111; hr4031 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4198 : R.eq 3 8 = false → R.eq 3 17 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4086; let u2 := hm4096; hr4081 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c4199 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4048; let u2 := hm4145; hr4082 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4211 : R.eq 1 9 = false → R.eq 1 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4072; let u1 := hm4111; let u2 := hm4141; hr4107 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4212 : R.eq 9 11 = false → R.eq 11 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4064; let u1 := hm4111; let u2 := hm4127; hr4108 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c4220 : R.eq 12 19 = false → R.eq 13 17 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4077; let u1 := hm4080; let u2 := hm4099; hr4119 (R.symmF u1) a1 a2 u2 a0 u0
  have c4223 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4064; let u1 := hm4080; let u2 := hm4099; hr4122 u0 a0 a1 (R.symmF u1) a2 u2
  have c4231 : R.eq 0 8 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4084; let u2 := hm4116; hr4133 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4248 : R.eq 2 19 = false → R.eq 4 8 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4026; let u2 := hm4116; hr4154 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4249 : R.eq 8 13 = false → R.eq 13 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4053; let u1 := hm4086; let u2 := hm4161; hr4155 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4253 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun _ a1 a2 => let u0 := hm4010; let u1 := hm4016; let u2 := hm4019; let u3 := hm4025; let u4 := hm4048; let u5 := hm4068; let u6 := hm4072; let u7 := hm4077; let u8 := hm4103; let u9 := hm4111; let u10 := hm4128; let u11 := hm4129; let u12 := hm4141; let u13 := hm4145; let u14 := hm4161; let u15 := of_f (fun u_h => c4199 a1 u_h a2); let u16 := R.transF2 (R.symm 14 17 u15) u7; let u17 := R.transF1 (R.symm 14 17 u15) u14; let u18 := R.transF1 u15 u1; let u19 := of_f (fun u_h => c4223 u_h a1 u17); let u20 := R.transF1 u19 u10; let u21 := R.symm 14 1 (r4_2 hr4002 (R.symmF u4) (R.symmF u18) (R.symmF u6) (R.symmF u20) (R.symmF u12)); let u22 := R.transF2 (R.symm 1 14 u21) u16; let u23 := R.transF2 (R.symm 1 14 u21) (R.symmF u11); let u24 := of_f (fun u_h => c4211 u20 u22 u_h); let u25 := R.transF1 (R.symm 5 19 u24) u8; let u26 := R.transF1 (R.symm 5 19 u24) u5; let u27 := R.transF2 (R.symm 5 19 u24) (R.symmF u0); let u28 := of_f (fun u_h => c4248 u25 u_h u26); let u29 := R.symm 4 1 (r4_4 hr4160 (R.symmF u3) (R.symmF u27) (R.symmF u23) u5 (R.symmF u12)); R.transC u29 u28 u2
  have c4254 : R.eq 1 4 = false → R.eq 1 7 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4068; let u2 := hm4141; hr4160 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 (R.symmF a0) (R.symmF u2)
  have c4259 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 _ => let u0 := hm4010; let u1 := hm4016; let u2 := hm4019; let u3 := hm4048; let u4 := hm4068; let u5 := hm4072; let u6 := hm4077; let u7 := hm4103; let u8 := hm4111; let u9 := hm4128; let u10 := hm4129; let u11 := hm4141; let u12 := hm4161; let u13 := R.transF2 (R.symm 14 17 a0) u6; let u14 := R.transF1 (R.symm 14 17 a0) u12; let u15 := R.transF1 (R.symm 14 17 a0) u3; let u16 := R.transF1 a0 u1; let u17 := of_f (fun u_h => c4223 u_h u15 u14); let u18 := R.transF1 u17 u9; let u19 := R.symm 14 1 (r4_2 hr4002 (R.symmF u3) (R.symmF u16) (R.symmF u5) (R.symmF u18) (R.symmF u11)); let u20 := R.transF2 (R.symm 1 14 u19) u13; let u21 := of_f (fun u_h => c4211 u18 u20 u_h); let u22 := R.transF2 (R.symm 1 14 u19) (R.symmF u10); let u23 := R.transF1 (R.symm 5 19 u21) u7; let u24 := R.transF1 (R.symm 5 19 u21) u4; let u25 := of_f (fun u_h => c4248 u23 u_h u24); let u26 := R.transF2 (R.symm 5 19 u21) (R.symmF u0); let u27 := of_f (fun u_h => c4254 u_h u22 u26); R.transC u27 u25 u2
  have c4260 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4053; let u1 := hm4055; let u2 := hm4064; let u3 := hm4085; let u4 := hm4086; let u5 := hm4088; let u6 := hm4094; let u7 := hm4096; let u8 := hm4098; let u9 := hm4111; let u10 := hm4115; let u11 := hm4116; let u12 := hm4128; let u13 := hm4145; let u14 := hm4161; let u15 := of_t (fun u_h => c4259 u_h a0); let u16 := R.transF1 (R.symm 19 20 a0) u9; let u17 := of_f (fun u_h => c4199 u_h u15 u16); let u18 := R.transF1 (R.symm 9 17 u17) u1; let u19 := R.transF1 (R.symm 9 17 u17) (R.symmF u2); let u20 := R.symm 18 14 (r4_4 hr4087 u7 (R.symmF u19) (R.symmF u15) (R.symmF u6) u14); let u21 := of_f (fun u_h => c4249 u_h u19 u15); let u22 := R.transF1 (R.symm 14 18 u20) u0; let u23 := R.transF2 u21 u11; let u24 := R.transF1 u21 u8; let u25 := of_f (fun u_h => c4198 u_h u18 u22); let u26 := of_f (fun u_h => c4220 u_h u19 u23); let u27 := R.transF1 (R.symm 3 8 u25) u3; let u28 := R.transF1 (R.symm 12 19 u26) u12; let u29 := R.transF1 (R.symm 12 19 u26) u5; let u30 := of_f (fun u_h => c4231 u27 u_h u28); let u31 := of_f (fun u_h => c4248 u29 u24 u_h); R.transC u30 (R.symm 4 19 u31) u10
  have c4261 : R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4053; let u1 := hm4055; let u2 := hm4064; let u3 := hm4085; let u4 := hm4086; let u5 := hm4088; let u6 := hm4094; let u7 := hm4096; let u8 := hm4098; let u9 := hm4115; let u10 := hm4116; let u11 := hm4128; let u12 := hm4145; let u13 := hm4161; let u14 := of_f (fun u_h => c4199 u_h a0 a1); let u15 := R.transF1 (R.symm 9 17 u14) u1; let u16 := R.transF1 (R.symm 9 17 u14) (R.symmF u2); let u17 := R.symm 18 14 (r4_4 hr4087 u7 (R.symmF u16) (R.symmF a0) (R.symmF u6) u13); let u18 := of_f (fun u_h => c4249 u_h u16 a0); let u19 := R.transF1 (R.symm 14 18 u17) u0; let u20 := R.transF2 u18 u10; let u21 := R.transF1 u18 u8; let u22 := of_f (fun u_h => c4198 u_h u15 u19); let u23 := of_f (fun u_h => c4220 u_h u16 u20); let u24 := R.transF1 (R.symm 12 19 u23) u11; let u25 := R.transF1 (R.symm 12 19 u23) u5; let u26 := of_f (fun u_h => c4248 u25 u21 u_h); let u27 := R.transF1 (R.symm 3 8 u22) u3; let u28 := of_f (fun u_h => c4231 u27 u_h u24); R.transC u28 (R.symm 4 19 u26) u9
  have c4262 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4016; let u1 := hm4048; let u2 := hm4072; let u3 := hm4077; let u4 := hm4111; let u5 := hm4128; let u6 := hm4141; let u7 := hm4161; let u8 := of_t (fun u_h => c4260 u_h); let u9 := of_f (fun u_h => c4261 u_h a0); let u10 := R.transF2 (R.symm 14 17 u9) u3; let u11 := R.transF1 (R.symm 14 17 u9) u7; let u12 := R.transF1 (R.symm 14 17 u9) u1; let u13 := of_f (fun u_h => c4223 u_h u12 u11); let u14 := R.transF1 u9 u0; let u15 := of_f (fun u_h => c4253 u_h u12 a0); let u16 := R.transF1 u13 u5; let u17 := R.transF2 (R.symm 5 20 u15) (R.symmF u8); let u18 := R.symm 14 1 (r4_2 hr4002 (R.symmF u1) (R.symmF u14) (R.symmF u2) (R.symmF u16) (R.symmF u6)); let u19 := of_f (fun u_h => c4211 u16 u_h u17); R.transC (R.symm 1 14 u18) u19 u10
  exact let u0 := hm3996; let u1 := hm4043; let u2 := hm4049; let u3 := hm4064; let u4 := hm4069; let u5 := hm4077; let u6 := hm4083; let u7 := hm4088; let u8 := hm4099; let u9 := hm4111; let u10 := hm4115; let u11 := hm4127; let u12 := hm4128; let u13 := hm4145; let u14 := of_f (fun u_h => c4262 u_h); let u15 := R.transF2 (R.symm 9 20 u14) (R.symmF u0); let u16 := R.transF2 (R.symm 9 20 u14) (R.symmF u13); let u17 := R.transF2 (R.symm 9 20 u14) (R.symmF u2); let u18 := R.transF2 (R.symm 9 20 u14) (R.symmF u1); let u19 := of_f (fun u_h => c4223 u17 u16 u_h); let u20 := r4_1 hr4023 u8 (R.symmF u17) u5 (R.symmF u16) (R.symmF u9); let u21 := R.transF2 (R.symm 13 17 u19) u5; let u22 := R.transF1 (R.symm 12 19 u20) u12; let u23 := R.transF1 (R.symm 12 19 u20) u7; let u24 := of_f (fun u_h => c4170 u15 u_h u21); let u25 := of_f (fun u_h => c4212 u18 u_h u21); let u26 := R.transF1 (R.symm 10 19 u24) u4; let u27 := R.transF1 (R.symm 11 19 u25) u6; let u28 := of_f (fun u_h => c4231 u_h u26 u22); let u29 := of_f (fun u_h => c4248 u23 u_h u27); R.transC u28 (R.symm 4 8 u29) u10

theorem bad24_33 : ¬ PathGood 2 4 (codeToTourney 7 139282) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 139282 c
  have hm3999 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4101 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4164 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4002 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4017 : R.eq 1 17 = false := hm2_of hnomono 0 2 6 rfl
  have hm4165 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4060 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4085 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4124 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4095 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4102 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4055 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4119 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4029 : R.eq 16 17 = false := R.symmF (hm2_of hnomono 2 6 1 rfl)
  have hm4120 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm4186 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4031 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4118 : R.eq 4 13 = false := hm2_of hnomono 1 3 5 rfl
  have hm4150 : R.eq 1 10 = false := R.symmF (hm2_of hnomono 5 0 2 rfl)
  have hm4079 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4134 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4149 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4018 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4038 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4011 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4098 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4014 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4040 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4138 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4062 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4064 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4106 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4028 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4182 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4024 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm4068 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4003 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4065 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4103 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4133 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4148 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hr4047 : R.eq 11 4 = false → R.eq 11 3 = false → R.eq 11 1 = false → R.eq 4 3 = false → R.eq 4 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 5 1 3 0 2 rfl
  have hr4059 : R.eq 1 17 = false → R.eq 1 20 = false → R.eq 1 14 = false → R.eq 17 20 = false → R.eq 17 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 0 2 6 5 4 rfl
  have hr4070 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 4 3 2 1 rfl
  have hr4077 : R.eq 0 1 = false → R.eq 0 17 = false → R.eq 0 19 = false → R.eq 1 17 = false → R.eq 1 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 1 0 2 6 4 rfl
  have hr4086 : R.eq 20 11 = false → R.eq 20 0 = false → R.eq 20 1 = false → R.eq 11 0 = false → R.eq 11 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 6 5 1 0 2 rfl
  have hr4092 : R.eq 12 17 = false → R.eq 12 16 = false → R.eq 12 0 = false → R.eq 17 16 = false → R.eq 17 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 5 2 6 1 0 rfl
  have hr4096 : R.eq 4 13 = false → R.eq 4 10 = false → R.eq 4 1 = false → R.eq 13 10 = false → R.eq 13 1 = false → R.eq 10 1 = false → False := hr4_of hnorain 1 3 5 0 2 rfl
  have hr4100 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4105 : R.eq 17 19 = false → R.eq 17 9 = false → R.eq 17 13 = false → R.eq 19 9 = false → R.eq 19 13 = false → R.eq 9 13 = false → False := hr4_of hnorain 2 6 4 3 5 rfl
  have hr4127 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 2 6 5 4 1 rfl
  have hr4130 : R.eq 17 19 = false → R.eq 17 7 = false → R.eq 17 4 = false → R.eq 19 7 = false → R.eq 19 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 2 6 4 1 3 rfl
  have hr4139 : R.eq 17 19 = false → R.eq 17 7 = false → R.eq 17 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 2 6 4 1 0 rfl
  have hr4142 : R.eq 13 12 = false → R.eq 13 17 = false → R.eq 13 19 = false → R.eq 12 17 = false → R.eq 12 19 = false → R.eq 17 19 = false → False := hr4_of hnorain 3 5 2 6 4 rfl
  have hr4037 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 9 = false → R.eq 17 19 = false → R.eq 17 9 = false → R.eq 19 9 = false → False := hr4_of hnorain 5 2 6 4 3 rfl
  have hr4036 : R.eq 17 20 = false → R.eq 17 11 = false → R.eq 17 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 2 6 5 1 0 rfl
  have hr4160 : R.eq 4 13 = false → R.eq 4 12 = false → R.eq 4 17 = false → R.eq 13 12 = false → R.eq 13 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 1 3 5 2 6 rfl
  have hr4172 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 4 = false → R.eq 8 2 = false → R.eq 8 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 4 2 1 3 rfl
  have hr4173 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 5 2 1 0 rfl
  have hr4180 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 4 = false → R.eq 14 7 = false → R.eq 14 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 6 5 4 1 3 rfl
  have hr4183 : R.eq 4 3 = false → R.eq 4 1 = false → R.eq 4 17 = false → R.eq 3 1 = false → R.eq 3 17 = false → R.eq 1 17 = false → False := hr4_of hnorain 1 3 0 2 6 rfl
  have hr3991 : R.eq 19 8 = false → R.eq 19 2 = false → R.eq 19 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 6 4 2 1 0 rfl
  have hr4016 : R.eq 14 8 = false → R.eq 14 17 = false → R.eq 14 16 = false → R.eq 8 17 = false → R.eq 8 16 = false → R.eq 17 16 = false → False := hr4_of hnorain 5 4 2 6 1 rfl
  have hr3998 : R.eq 8 17 = false → R.eq 8 16 = false → R.eq 8 0 = false → R.eq 17 16 = false → R.eq 17 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 4 2 6 1 0 rfl
  have hr4023 : R.eq 9 13 = false → R.eq 9 11 = false → R.eq 9 0 = false → R.eq 13 11 = false → R.eq 13 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 4 3 5 1 0 rfl
  have c4198 : R.eq 1 4 = false → R.eq 1 11 = false → R.eq 3 11 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4101; let u2 := hm4164; hr4047 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4208 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4017; let u2 := hm4165; hr4059 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4212 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4060; let u1 := hm4085; let u2 := hm4124; hr4070 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4218 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 1 19 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4095; let u2 := hm4102; hr4077 u2 a0 a1 u0 a2 u1
  have c4223 : R.eq 0 20 = false → R.eq 1 11 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4055; let u1 := hm4102; let u2 := hm4119; hr4086 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4229 : R.eq 0 12 = false → R.eq 0 17 = false → R.eq 12 16 = false → False := fun a0 a1 a2 => let u0 := hm4029; let u1 := hm4120; let u2 := hm4186; hr4092 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4232 : R.eq 1 4 = false → R.eq 1 13 = false → R.eq 4 10 = false → False := fun a0 a1 a2 => let u0 := hm4031; let u1 := hm4118; let u2 := hm4150; hr4096 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4235 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4060; let u2 := hm4165; hr4100 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4236 : R.eq 9 17 = false → R.eq 13 17 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4079; let u1 := hm4095; let u2 := hm4134; hr4105 u1 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u0
  have c4249 : R.eq 7 17 = false → R.eq 7 20 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4149; let u2 := hm4165; hr4127 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4252 : R.eq 4 17 = false → R.eq 4 19 = false → R.eq 7 17 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4038; let u2 := hm4095; hr4130 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4258 : R.eq 0 17 = false → R.eq 0 19 = false → R.eq 7 17 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4018; let u2 := hm4095; hr4139 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4261 : R.eq 12 19 = false → R.eq 13 17 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4095; let u1 := hm4098; let u2 := hm4120; hr4142 (R.symmF u1) a1 a2 u2 a0 u0
  have c4264 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4095; let u1 := hm4098; let u2 := hm4120; let u3 := hm4134; let u4 := of_f (fun u_h => c4236 a1 a2 u_h); let u5 := R.transF1 (R.symm 13 19 u4) u1; hr4037 u2 u5 (R.symmF a0) u0 (R.symmF a1) (R.symmF u3)
  have c4275 : R.eq 0 17 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4055; let u2 := hm4102; let u3 := hm4119; let u4 := hm4165; let u5 := R.symm 17 11 (r4_1 hr4036 u4 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u3)); let u6 := R.transF1 u5 u0; c4223 a1 u6 a2
  have c4276 : R.eq 4 12 = false → R.eq 4 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4098; let u1 := hm4118; let u2 := hm4120; hr4160 u1 a0 a1 (R.symmF u0) a2 u2
  have c4286 : R.eq 2 19 = false → R.eq 4 8 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4040; let u2 := hm4138; hr4172 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4287 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4062; let u1 := hm4064; let u2 := hm4106; hr4173 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4294 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4038; let u2 := hm4149; hr4180 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4296 : R.eq 1 4 = false → R.eq 3 17 = false → R.eq 4 17 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4017; let u2 := hm4164; hr4183 (R.symmF u0) (R.symmF a0) a2 (R.symmF u2) a1 u1
  have c4300 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4014; let u1 := hm4028; let u2 := hm4060; let u3 := hm4062; let u4 := hm4085; let u5 := hm4106; let u6 := hm4118; let u7 := hm4124; let u8 := hm4149; let u9 := hm4182; let u10 := R.transF1 (R.symm 14 17 a0) u9; let u11 := R.transF1 (R.symm 14 17 a0) u8; let u12 := R.transF1 (R.symm 14 17 a0) u2; let u13 := R.transF1 a0 u1; let u14 := R.transF1 a1 u3; let u15 := of_f (fun u_h => c4261 u14 u10 u_h); let u16 := of_f (fun u_h => c4264 u_h u12 u10); let u17 := R.transF1 (R.symm 13 19 u15) u6; let u18 := R.transF1 u16 u5; let u19 := of_f (fun u_h => c4252 u_h u17 u11); let u20 := of_f (fun u_h => c4212 u18 u_h u13); let u21 := R.trans 4 17 14 u19 (R.symm 14 17 a0); R.transC u20 (R.symm 4 14 u21) u0
  have c4301 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4011; let u1 := hm4018; let u2 := hm4024; let u3 := hm4038; let u4 := hm4062; let u5 := hm4068; let u6 := hm4079; let u7 := hm4095; let u8 := hm4102; let u9 := hm4118; let u10 := hm4120; let u11 := hm4134; let u12 := hm4149; let u13 := hm4165; let u14 := hm4186; let u15 := of_t (fun u_h => c4300 u_h a0); let u16 := R.transF1 (R.symm 19 20 a0) u11; let u17 := R.transF1 a0 u4; let u18 := R.transF1 (R.symm 19 20 a0) u1; let u19 := of_f (fun u_h => c4235 u_h u15 u16); let u20 := of_f (fun u_h => c4249 u_h u18 u15); let u21 := R.transF1 (R.symm 9 17 u19) u5; let u22 := R.transF1 (R.symm 9 17 u19) (R.symmF u6); let u23 := R.transF1 (R.symm 7 17 u20) u0; let u24 := R.transF1 (R.symm 7 17 u20) u3; let u25 := of_f (fun u_h => c4296 u_h u21 u24); let u26 := of_f (fun u_h => c4261 u17 u22 u_h); let u27 := R.transF1 (R.symm 13 19 u26) u9; let u28 := of_f (fun u_h => c4276 u_h u24 u22); let u29 := R.transF2 u28 u2; let u30 := of_f (fun u_h => c4229 u_h u23 u29); let u31 := R.transF2 (R.symm 0 12 u30) u17; let u32 := of_f (fun u_h => c4218 u23 u31 u_h); R.transC (R.symm 1 4 u25) u32 u27
  have c4302 : R.eq 1 20 = true → R.eq 0 17 = false → R.eq 2 20 = false → R.eq 12 19 = false → False := fun a0 a1 a2 a3 => let u0 := hm4095; let u1 := hm4102; let u2 := of_t (fun u_h => c4301 u_h); let u3 := R.transF1 (R.symm 1 20 a0) u1; let u4 := of_f (fun u_h => c4287 u_h u3 a2); let u5 := R.transF2 (R.symm 1 20 a0) (R.symmF u2); let u6 := of_f (fun u_h => c4218 a1 u_h u5); R.transC (R.symm 0 12 u4) u6 a3
  have c4303 : R.eq 2 20 = false → R.eq 0 17 = false → R.eq 12 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 a3 => let u0 := hm4003; let u1 := hm4024; let u2 := hm4029; let u3 := hm4040; let u4 := hm4064; let u5 := hm4065; let u6 := hm4095; let u7 := hm4102; let u8 := hm4103; let u9 := hm4118; let u10 := hm4133; let u11 := hm4138; let u12 := hm4150; let u13 := hm4165; let u14 := hm4182; let u15 := hm4186; let u16 := of_t (fun u_h => c4301 u_h); let u17 := of_t (fun u_h => c4302 u_h a1 a0 a2); let u18 := of_f (fun u_h => c4275 a1 u_h u17); let u19 := R.transF2 (R.symm 0 20 u18) (R.symmF u16); let u20 := of_f (fun u_h => c4258 a1 u19 u_h); let u21 := of_f (fun u_h => c4218 a1 u19 u_h); let u22 := R.transF2 (R.symm 7 17 u20) u13; let u23 := of_f (fun u_h => c4208 u_h u17 a3); let u24 := R.transF1 (R.symm 1 19 u21) (R.symmF u10); let u25 := R.symm 8 0 (r4_4 hr3991 (R.symmF u11) (R.symmF u24) (R.symmF u19) (R.symmF u3) (R.symmF u4)); let u26 := R.transF2 u25 u15; let u27 := r4_2 hr4016 (R.symmF u5) a3 u8 u26 (R.symmF u2); let u28 := R.transF1 u27 u1; let u29 := of_f (fun u_h => c4294 u28 u_h u22); let u30 := R.transF2 (R.symm 4 20 u29) (R.symmF u0); let u31 := R.transF2 (R.symm 1 14 u23) (R.symmF u28); let u32 := of_f (fun u_h => c4232 u31 u_h u30); R.transC (R.symm 1 13 u32) u23 u14
  have c4304 : R.eq 0 17 = false → R.eq 12 19 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4064; let u1 := hm4133; let u2 := hm4165; let u3 := of_f (fun u_h => c4303 u_h a0 a1 a2); let u4 := R.transF1 (R.symm 2 20 u3) u0; let u5 := R.transF1 (R.symm 2 20 u3) u1; c4275 a0 u4 u5
  have c4305 : R.eq 12 19 = false → R.eq 14 17 = false → False := fun a0 a1 => let u0 := hm4040; let u1 := hm4064; let u2 := hm4095; let u3 := hm4103; let u4 := hm4120; let u5 := hm4138; let u6 := hm4165; let u7 := of_t (fun u_h => c4301 u_h); let u8 := of_f (fun u_h => c4304 u_h a0 a1); let u9 := R.transF2 (R.symm 0 17 u8) u2; let u10 := R.transF2 (R.symm 0 17 u8) (R.symmF u3); let u11 := R.symm 19 2 (r4_1 hr3991 (R.symmF u5) (R.symmF u9) (R.symmF u0) (R.symmF u10) (R.symmF u1)); let u12 := R.transF2 (R.symm 0 17 u8) u6; let u13 := R.transF2 (R.symm 0 17 u8) (R.symmF u4); let u14 := R.transF2 (R.symm 2 19 u11) u7; c4287 u13 u12 u14
  have c4306 : R.eq 0 17 = true → R.eq 2 19 = false → False := fun a0 a1 => let u0 := hm4040; let u1 := hm4064; let u2 := hm4095; let u3 := hm4103; let u4 := hm4138; let u5 := R.transF2 (R.symm 0 17 a0) (R.symmF u3); let u6 := R.symm 19 0 (r4_2 hr3991 (R.symmF u4) (R.symmF a1) (R.symmF u0) (R.symmF u5) (R.symmF u1)); R.transC (R.symm 0 17 a0) u6 u2
  have c4307 : R.eq 0 8 = false → R.eq 12 19 = true → False := fun a0 a1 => let u0 := hm4017; let u1 := hm4024; let u2 := hm4029; let u3 := hm4040; let u4 := hm4055; let u5 := hm4064; let u6 := hm4068; let u7 := hm4079; let u8 := hm4098; let u9 := hm4101; let u10 := hm4102; let u11 := hm4103; let u12 := hm4106; let u13 := hm4119; let u14 := hm4134; let u15 := hm4138; let u16 := hm4148; let u17 := hm4164; let u18 := hm4165; let u19 := hm4186; let u20 := of_t (fun u_h => c4301 u_h); let u21 := R.transF1 (R.symm 12 19 a1) (R.symmF u8); let u22 := R.transF1 (R.symm 12 19 a1) u12; let u23 := of_t (fun u_h => c4306 u_h u22); let u24 := R.symm 19 0 (r4_2 hr3991 (R.symmF u15) (R.symmF u22) (R.symmF u3) (R.symmF a0) (R.symmF u5)); let u25 := r4_1 hr3998 u11 (R.symmF a0) (R.symmF u2) (R.symmF u23) (R.symmF u19); let u26 := R.transF1 (R.symm 0 19 u24) (R.symmF u10); let u27 := R.transF2 (R.symm 0 19 u24) u20; let u28 := R.transF2 (R.symm 0 19 u24) (R.symmF u21); let u29 := R.transF2 (R.symm 0 19 u24) (R.symmF u14); let u30 := R.transF1 u25 u1; let u31 := R.symm 17 11 (r4_1 hr4036 u18 (R.symmF u23) (R.symmF u4) (R.symmF u27) (R.symmF u13)); let u32 := r4_1 hr4023 u7 (R.symmF u29) (R.symmF u16) (R.symmF u28) (R.symmF u13); let u33 := of_f (fun u_h => c4286 u22 u30 u_h); let u34 := R.transF1 u31 u0; let u35 := R.transF1 (R.symm 9 11 u32) u6; let u36 := R.transF1 u33 u26; c4198 u36 u34 u35
  have c4308 : R.eq 14 17 = false → False := fun a0 => let u0 := hm4003; let u1 := hm4024; let u2 := hm4029; let u3 := hm4065; let u4 := hm4095; let u5 := hm4098; let u6 := hm4102; let u7 := hm4103; let u8 := hm4118; let u9 := hm4120; let u10 := hm4138; let u11 := hm4150; let u12 := hm4165; let u13 := hm4186; let u14 := of_f (fun u_h => c4305 u_h a0); let u15 := of_f (fun u_h => c4307 u_h u14); let u16 := R.transF1 (R.symm 12 19 u14) (R.symmF u5); let u17 := R.transF1 u14 u10; let u18 := R.transF2 (R.symm 0 8 u15) u10; let u19 := R.transF2 (R.symm 0 8 u15) u7; let u20 := R.transF2 (R.symm 0 8 u15) u17; let u21 := R.transF2 u15 u13; let u22 := of_f (fun u_h => c4218 u19 u18 u_h); let u23 := of_f (fun u_h => c4258 u19 u18 u_h); let u24 := of_f (fun u_h => c4229 u20 u19 u_h); let u25 := r4_2 hr4016 (R.symmF u3) a0 u7 u21 (R.symmF u2); let u26 := R.transF2 (R.symm 1 19 u22) (R.symmF u16); let u27 := R.trans 1 19 12 u22 (R.symm 12 19 u14); let u28 := R.transF2 (R.symm 7 17 u23) u12; let u29 := R.transF1 u24 u1; let u30 := R.transF1 u25 u1; let u31 := R.transF2 (R.symm 1 12 u27) (R.symmF u29); let u32 := of_f (fun u_h => c4294 u30 u_h u28); let u33 := of_f (fun u_h => c4232 u31 u26 u_h); R.transC (R.symm 4 10 u33) u32 u0
  exact let u0 := hm4014; let u1 := hm4028; let u2 := hm4060; let u3 := hm4085; let u4 := hm4106; let u5 := hm4118; let u6 := hm4124; let u7 := hm4134; let u8 := hm4149; let u9 := hm4182; let u10 := of_f (fun u_h => c4308 u_h); let u11 := R.transF1 (R.symm 14 17 u10) u9; let u12 := R.transF1 (R.symm 14 17 u10) u8; let u13 := R.transF1 (R.symm 14 17 u10) u2; let u14 := R.transF1 u10 u1; let u15 := of_f (fun u_h => c4236 u13 u11 u_h); let u16 := of_f (fun u_h => c4264 u_h u13 u11); let u17 := R.transF1 (R.symm 13 19 u15) u5; let u18 := R.transF1 u16 u4; let u19 := of_f (fun u_h => c4252 u_h u17 u12); let u20 := of_f (fun u_h => c4212 u18 u_h u14); let u21 := R.trans 4 17 14 u19 (R.symm 14 17 u10); R.transC u20 (R.symm 4 14 u21) u0

theorem bad24_34 : ¬ PathGood 2 4 (codeToTourney 7 139344) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 139344 c
  have hm4034 : R.eq 10 13 = false := R.symmF (hm2_of hnomono 3 5 0 rfl)
  have hm4093 : R.eq 9 13 = false := hm2_of hnomono 4 3 5 rfl
  have hm4151 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4028 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4064 : R.eq 3 18 = false := R.symmF (hm2_of hnomono 6 3 0 rfl)
  have hm4136 : R.eq 17 18 = false := hm2_of hnomono 2 6 3 rfl
  have hm4016 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4113 : R.eq 17 19 = false := hm2_of hnomono 2 6 4 rfl
  have hm4139 : R.eq 12 17 = false := hm2_of hnomono 5 2 6 rfl
  have hm3998 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4073 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4183 : R.eq 17 20 = false := hm2_of hnomono 2 6 5 rfl
  have hm4104 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4181 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4023 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm4137 : R.eq 4 13 = false := hm2_of hnomono 1 3 5 rfl
  have hm4116 : R.eq 12 13 = false := R.symmF (hm2_of hnomono 3 5 2 rfl)
  have hm4133 : R.eq 13 18 = false := R.symmF (hm2_of hnomono 6 3 5 rfl)
  have hm3999 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4024 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm4156 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4010 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4074 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4124 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4078 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4121 : R.eq 8 17 = false := hm2_of hnomono 4 2 6 rfl
  have hm4201 : R.eq 13 14 = false := hm2_of hnomono 3 5 4 rfl
  have hm4025 : R.eq 5 17 = false := hm2_of hnomono 3 2 6 rfl
  have hm4049 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4097 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4142 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4166 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4027 : R.eq 16 17 = false := R.symmF (hm2_of hnomono 2 6 1 rfl)
  have hm4050 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4077 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4082 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4155 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4168 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm4187 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4205 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4164 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4068 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4119 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4163 : R.eq 11 13 = false := R.symmF (hm2_of hnomono 3 5 1 rfl)
  have hr4055 : R.eq 19 9 = false → R.eq 19 13 = false → R.eq 19 10 = false → R.eq 9 13 = false → R.eq 9 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 6 4 3 5 0 rfl
  have hr4061 : R.eq 17 18 = false → R.eq 17 3 = false → R.eq 17 6 = false → R.eq 18 3 = false → R.eq 18 6 = false → R.eq 3 6 = false → False := hr4_of hnorain 2 6 3 0 4 rfl
  have hr4071 : R.eq 12 17 = false → R.eq 12 19 = false → R.eq 12 7 = false → R.eq 17 19 = false → R.eq 17 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 2 6 4 1 rfl
  have hr4118 : R.eq 17 20 = false → R.eq 17 14 = false → R.eq 17 9 = false → R.eq 20 14 = false → R.eq 20 9 = false → R.eq 14 9 = false → False := hr4_of hnorain 2 6 5 4 3 rfl
  have hr4145 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 4 3 2 0 rfl
  have hr4160 : R.eq 16 4 = false → R.eq 16 13 = false → R.eq 16 10 = false → R.eq 4 13 = false → R.eq 4 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 6 1 3 5 0 rfl
  have hr4162 : R.eq 9 13 = false → R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 12 = false → R.eq 13 17 = false → R.eq 12 17 = false → False := hr4_of hnorain 4 3 5 2 6 rfl
  have hr4176 : R.eq 17 18 = false → R.eq 17 13 = false → R.eq 17 10 = false → R.eq 18 13 = false → R.eq 18 10 = false → R.eq 13 10 = false → False := hr4_of hnorain 2 6 3 5 0 rfl
  have hr4177 : R.eq 20 10 = false → R.eq 20 6 = false → R.eq 20 7 = false → R.eq 10 6 = false → R.eq 10 7 = false → R.eq 6 7 = false → False := hr4_of hnorain 6 5 0 4 1 rfl
  have hr4180 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 4 = false → R.eq 12 2 = false → R.eq 12 4 = false → R.eq 2 4 = false → False := hr4_of hnorain 6 5 2 1 3 rfl
  have hr4194 : R.eq 13 14 = false → R.eq 13 8 = false → R.eq 13 17 = false → R.eq 14 8 = false → R.eq 14 17 = false → R.eq 8 17 = false → False := hr4_of hnorain 3 5 4 2 6 rfl
  have hr4199 : R.eq 9 5 = false → R.eq 9 17 = false → R.eq 9 20 = false → R.eq 5 17 = false → R.eq 5 20 = false → R.eq 17 20 = false → False := hr4_of hnorain 4 3 2 6 5 rfl
  have hr4017 : R.eq 6 9 = false → R.eq 6 13 = false → R.eq 6 12 = false → R.eq 9 13 = false → R.eq 9 12 = false → R.eq 13 12 = false → False := hr4_of hnorain 0 4 3 5 2 rfl
  have hr4075 : R.eq 9 13 = false → R.eq 9 12 = false → R.eq 9 2 = false → R.eq 13 12 = false → R.eq 13 2 = false → R.eq 12 2 = false → False := hr4_of hnorain 4 3 5 2 1 rfl
  have hr3993 : R.eq 13 12 = false → R.eq 13 2 = false → R.eq 13 0 = false → R.eq 12 2 = false → R.eq 12 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 3 5 2 1 0 rfl
  have hr4004 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 1 = false → R.eq 9 5 = false → R.eq 9 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 5 4 3 2 0 rfl
  have hr3992 : R.eq 17 20 = false → R.eq 17 11 = false → R.eq 17 4 = false → R.eq 20 11 = false → R.eq 20 4 = false → R.eq 11 4 = false → False := hr4_of hnorain 2 6 5 1 3 rfl
  have c4218 : R.eq 9 10 = false → R.eq 10 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4093; let u2 := hm4151; hr4055 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4221 : R.eq 3 17 = false → R.eq 6 17 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4064; let u2 := hm4136; hr4061 u2 (R.symmF a0) (R.symmF a1) (R.symmF u1) (R.symmF a2) u0
  have c4227 : R.eq 7 12 = false → R.eq 7 17 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4113; let u2 := hm4139; hr4071 u2 a2 (R.symmF a0) u1 (R.symmF a1) (R.symmF u0)
  have c4257 : R.eq 9 17 = false → R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4073; let u2 := hm4183; hr4118 u2 (R.symmF a1) (R.symmF a0) (R.symmF u0) (R.symmF a2) (R.symmF u1)
  have c4272 : R.eq 1 9 = false → R.eq 1 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4104; let u1 := hm4151; let u2 := hm4181; hr4145 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4284 : R.eq 4 10 = false → R.eq 10 16 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4023; let u1 := hm4034; let u2 := hm4137; hr4160 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u1)
  have c4286 : R.eq 9 12 = false → R.eq 9 17 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4093; let u1 := hm4116; let u2 := hm4139; hr4162 u0 a0 a1 (R.symmF u1) a2 u2
  have c4296 : R.eq 10 17 = false → R.eq 10 18 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4034; let u1 := hm4133; let u2 := hm4136; hr4176 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4297 : R.eq 6 20 = false → R.eq 7 10 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4024; let u2 := hm4156; hr4177 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4300 : R.eq 2 20 = false → R.eq 4 12 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4074; let u2 := hm4124; hr4180 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4311 : R.eq 8 13 = false → R.eq 13 17 = false → R.eq 14 17 = false → False := fun a0 a1 a2 => let u0 := hm4078; let u1 := hm4121; let u2 := hm4201; hr4194 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4316 : R.eq 5 20 = false → R.eq 9 17 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4104; let u2 := hm4183; hr4199 (R.symmF u1) a1 a2 u0 a0 u2
  have c4323 : R.eq 14 17 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4049; let u1 := hm4073; let u2 := hm4074; let u3 := hm4097; let u4 := hm4113; let u5 := hm4139; let u6 := hm4142; let u7 := hm4151; let u8 := hm4166; let u9 := R.transF1 (R.symm 14 17 a0) u1; let u10 := R.transF1 (R.symm 19 20 a1) u7; let u11 := of_f (fun u_h => c4316 u_h u9 u10); let u12 := R.transF1 (R.symm 14 17 a0) u8; let u13 := R.transF1 a1 u2; let u14 := R.transF1 (R.symm 5 20 u11) u6; let u15 := R.transF1 (R.symm 5 20 u11) u3; let u16 := of_f (fun u_h => c4227 u_h u12 u13); let u17 := of_f (fun u_h => c4300 u14 u_h u15); R.transC u17 (R.symm 7 12 u16) u0
  have c4324 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4010; let u1 := hm4024; let u2 := hm4027; let u3 := hm4050; let u4 := hm4064; let u5 := hm4077; let u6 := hm4082; let u7 := hm4093; let u8 := hm4113; let u9 := hm4116; let u10 := hm4124; let u11 := hm4133; let u12 := hm4136; let u13 := hm4139; let u14 := hm4151; let u15 := hm4155; let u16 := hm4168; let u17 := hm4183; let u18 := hm4187; let u19 := hm4201; let u20 := hm4205; let u21 := of_t (fun u_h => c4323 u_h a0); let u22 := R.transF1 (R.symm 19 20 a0) u14; let u23 := of_f (fun u_h => c4257 u_h u21 u22); let u24 := R.transF1 (R.symm 9 17 u23) u6; let u25 := R.transF1 (R.symm 9 17 u23) u16; let u26 := R.transF1 (R.symm 9 17 u23) (R.symmF u7); let u27 := R.transF2 (R.symm 9 17 u23) (R.symmF u13); let u28 := of_f (fun u_h => c4221 u24 u25 u_h); let u29 := of_f (fun u_h => c4311 u_h u26 u21); let u30 := R.transF1 (R.symm 6 18 u28) (R.symmF u1); let u31 := R.transF2 (R.symm 6 18 u28) (R.symmF u11); let u32 := R.transF2 u29 u15; let u33 := R.transF1 (R.symm 8 13 u29) u3; let u34 := of_f (fun u_h => c4296 u_h u30 u26); let u35 := r4_2 hr4017 u16 u31 u7 u27 (R.symmF u9); let u36 := R.symm 9 2 (r4_2 hr4075 u7 u27 (R.symmF u9) (R.symmF u33) (R.symmF u10)); let u37 := R.transF2 (R.symm 10 17 u34) u8; let u38 := R.transF2 (R.symm 10 17 u34) (R.symmF u2); let u39 := R.transF1 (R.symm 6 12 u35) u18; let u40 := R.transF1 (R.symm 2 9 u36) (R.symmF u0); let u41 := of_f (fun u_h => c4218 u_h u37 u32); let u42 := R.symm 13 0 (r4_2 hr3993 (R.symmF u9) (R.symmF u33) (R.symmF u10) (R.symmF u39) (R.symmF u5)); let u43 := R.transF1 (R.symm 9 10 u41) u40; let u44 := R.transF2 u42 u20; c4284 u43 u38 u44
  have c4325 : R.eq 14 17 = false → R.eq 9 20 = false → False := fun a0 a1 => let u0 := hm4010; let u1 := hm4024; let u2 := hm4027; let u3 := hm4050; let u4 := hm4064; let u5 := hm4077; let u6 := hm4082; let u7 := hm4093; let u8 := hm4113; let u9 := hm4116; let u10 := hm4124; let u11 := hm4133; let u12 := hm4136; let u13 := hm4139; let u14 := hm4151; let u15 := hm4155; let u16 := hm4168; let u17 := hm4183; let u18 := hm4187; let u19 := hm4201; let u20 := hm4205; let u21 := of_f (fun u_h => c4257 u_h a0 a1); let u22 := R.transF1 (R.symm 9 17 u21) u6; let u23 := R.transF1 (R.symm 9 17 u21) u16; let u24 := R.transF1 (R.symm 9 17 u21) (R.symmF u7); let u25 := R.transF2 (R.symm 9 17 u21) (R.symmF u13); let u26 := of_f (fun u_h => c4221 u22 u23 u_h); let u27 := of_f (fun u_h => c4311 u_h u24 a0); let u28 := R.transF1 (R.symm 6 18 u26) (R.symmF u1); let u29 := R.transF2 (R.symm 6 18 u26) (R.symmF u11); let u30 := R.transF2 u27 u15; let u31 := R.transF1 (R.symm 8 13 u27) u3; let u32 := of_f (fun u_h => c4296 u_h u28 u24); let u33 := r4_2 hr4017 u16 u29 u7 u25 (R.symmF u9); let u34 := R.symm 9 2 (r4_2 hr4075 u7 u25 (R.symmF u9) (R.symmF u31) (R.symmF u10)); let u35 := R.transF2 (R.symm 10 17 u32) u8; let u36 := of_f (fun u_h => c4218 u_h u35 u30); let u37 := R.transF2 (R.symm 10 17 u32) (R.symmF u2); let u38 := R.transF1 (R.symm 6 12 u33) u18; let u39 := R.transF1 (R.symm 2 9 u34) (R.symmF u0); let u40 := R.transF1 (R.symm 9 10 u36) u39; let u41 := R.symm 13 0 (r4_2 hr3993 (R.symmF u9) (R.symmF u31) (R.symmF u10) (R.symmF u38) (R.symmF u5)); let u42 := of_f (fun u_h => c4284 u40 u37 u_h); R.transC u41 u42 u20
  have c4326 : R.eq 9 20 = false → False := fun a0 => let u0 := hm4025; let u1 := hm4073; let u2 := hm4104; let u3 := hm4113; let u4 := hm4151; let u5 := hm4164; let u6 := hm4181; let u7 := hm4201; let u8 := of_t (fun u_h => c4324 u_h); let u9 := of_f (fun u_h => c4325 u_h a0); let u10 := R.transF2 (R.symm 14 17 u9) u3; let u11 := R.transF1 (R.symm 14 17 u9) u7; let u12 := R.transF1 (R.symm 14 17 u9) u1; let u13 := of_f (fun u_h => c4286 u_h u12 u11); let u14 := R.transF1 u9 u0; let u15 := of_f (fun u_h => c4316 u_h u12 a0); let u16 := R.transF1 u13 u5; let u17 := R.transF2 (R.symm 5 20 u15) (R.symmF u8); let u18 := R.symm 14 1 (r4_2 hr4004 (R.symmF u1) (R.symmF u14) (R.symmF u2) (R.symmF u16) (R.symmF u6)); let u19 := of_f (fun u_h => c4272 u16 u_h u17); R.transC (R.symm 1 14 u18) u19 u10
  exact let u0 := hm3999; let u1 := hm4016; let u2 := hm4049; let u3 := hm4068; let u4 := hm4074; let u5 := hm4093; let u6 := hm4113; let u7 := hm4119; let u8 := hm4137; let u9 := hm4151; let u10 := hm4163; let u11 := hm4168; let u12 := hm4183; let u13 := of_f (fun u_h => c4326 u_h); let u14 := R.transF1 (R.symm 9 20 u13) u11; let u15 := R.transF2 (R.symm 9 20 u13) (R.symmF u0); let u16 := R.transF2 (R.symm 9 20 u13) (R.symmF u12); let u17 := R.transF2 (R.symm 9 20 u13) (R.symmF u4); let u18 := of_f (fun u_h => c4286 u17 u16 u_h); let u19 := R.transF2 (R.symm 13 17 u18) u6; let u20 := R.transF1 (R.symm 13 17 u18) u8; let u21 := R.transF1 (R.symm 13 17 u18) u10; let u22 := of_f (fun u_h => c4218 u15 u_h u19); let u23 := R.symm 20 4 (r4_4 hr3992 u12 (R.symmF u21) (R.symmF u20) (R.symmF u3) (R.symmF u7)); let u24 := R.transF1 u22 u1; let u25 := R.transF1 (R.symm 4 20 u23) (R.symmF u2); c4297 u14 u24 u25

theorem bad24_35 : ¬ PathGood 2 4 (codeToTourney 7 262161) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 262161 c
  have hm4015 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4074 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4076 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm3997 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4002 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4120 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4008 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4064 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4003 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4080 : R.eq 2 5 = false := R.symmF (hm2_of hnomono 3 2 1 rfl)
  have hm4110 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4009 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4021 : R.eq 4 18 = false := hm2_of hnomono 1 3 6 rfl
  have hm4023 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4109 : R.eq 1 5 = false := R.symmF (hm2_of hnomono 3 2 0 rfl)
  have hm4101 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4036 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4056 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4043 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4086 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4024 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4090 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4097 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4005 : R.eq 2 4 = false := hm2_of hnomono 2 1 3 rfl
  have hm4010 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4044 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4065 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm3996 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4091 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4099 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4053 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4089 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4018 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4077 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hr4019 : R.eq 13 18 = false → R.eq 13 17 = false → R.eq 13 2 = false → R.eq 18 17 = false → R.eq 18 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 5 3 6 2 1 rfl
  have hr4022 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 0 = false → R.eq 14 6 = false → R.eq 14 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 6 5 4 0 1 rfl
  have hr4031 : R.eq 18 17 = false → R.eq 18 1 = false → R.eq 18 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 3 6 2 0 1 rfl
  have hr4034 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 2 = false → R.eq 13 5 = false → R.eq 13 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 5 3 2 1 rfl
  have hr4037 : R.eq 7 4 = false → R.eq 7 18 = false → R.eq 7 20 = false → R.eq 4 18 = false → R.eq 4 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 4 1 3 6 5 rfl
  have hr4040 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 1 = false → R.eq 13 5 = false → R.eq 13 1 = false → R.eq 5 1 = false → False := hr4_of hnorain 6 5 3 2 0 rfl
  have hr4045 : R.eq 9 18 = false → R.eq 9 17 = false → R.eq 9 2 = false → R.eq 18 17 = false → R.eq 18 2 = false → R.eq 17 2 = false → False := hr4_of hnorain 4 3 6 2 1 rfl
  have hr4047 : R.eq 14 9 = false → R.eq 14 5 = false → R.eq 14 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 5 4 3 2 1 rfl
  have hr4048 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4058 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 2 = false → R.eq 9 5 = false → R.eq 9 2 = false → R.eq 5 2 = false → False := hr4_of hnorain 6 4 3 2 1 rfl
  have hr4081 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 6 5 4 0 rfl
  have hr4098 : R.eq 18 19 = false → R.eq 18 8 = false → R.eq 18 2 = false → R.eq 19 8 = false → R.eq 19 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 3 6 4 2 1 rfl
  have hr4100 : R.eq 2 4 = false → R.eq 2 18 = false → R.eq 2 20 = false → R.eq 4 18 = false → R.eq 4 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 2 1 3 6 5 rfl
  have hr4103 : R.eq 9 18 = false → R.eq 9 17 = false → R.eq 9 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 4 3 6 2 0 rfl
  have hr4107 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 3 6 4 1 rfl
  have hr4113 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr4115 : R.eq 17 2 = false → R.eq 17 4 = false → R.eq 17 3 = false → R.eq 2 4 = false → R.eq 2 3 = false → R.eq 4 3 = false → False := hr4_of hnorain 6 2 1 3 0 rfl
  have hr4119 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 5 3 0 1 rfl
  have hr4123 : R.eq 4 18 = false → R.eq 4 20 = false → R.eq 4 14 = false → R.eq 18 20 = false → R.eq 18 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 1 3 6 5 4 rfl
  have hr3993 : R.eq 13 18 = false → R.eq 13 17 = false → R.eq 13 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 5 3 6 2 0 rfl
  have c4130 : R.eq 2 13 = false → R.eq 2 18 = false → R.eq 13 17 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4074; let u2 := hm4076; hr4019 u1 a2 (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4132 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4002; let u2 := hm4120; hr4022 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4137 : R.eq 0 17 = false → R.eq 0 18 = false → R.eq 1 18 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4064; let u2 := hm4076; hr4031 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4138 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4080; let u2 := hm4110; hr4034 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4140 : R.eq 4 20 = false → R.eq 7 18 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4009; let u1 := hm4021; let u2 := hm4023; hr4037 (R.symmF u2) a1 a2 u1 a0 u0
  have c4142 : R.eq 1 13 = false → R.eq 1 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4109; let u2 := hm4110; hr4040 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4144 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4076; let u2 := hm4101; hr4045 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4145 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4056; let u2 := hm4080; hr4047 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4146 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4009; let u2 := hm4043; hr4048 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4151 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4056; let u1 := hm4080; let u2 := hm4086; hr4058 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4165 : R.eq 6 18 = false → R.eq 6 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4002; let u2 := hm4009; hr4081 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4176 : R.eq 2 18 = false → R.eq 2 19 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4090; let u2 := hm4097; hr4098 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4177 : R.eq 2 18 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4009; let u2 := hm4021; hr4100 u0 a0 a1 u2 a2 u1
  have c4179 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4076; let u2 := hm4101; hr4103 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4182 : R.eq 7 13 = false → R.eq 7 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4074; let u2 := hm4097; hr4107 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c4186 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4044; let u2 := hm4065; hr4113 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4188 : R.eq 2 3 = false → R.eq 3 17 = false → R.eq 4 17 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4005; let u2 := hm4015; hr4115 (R.symmF u2) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u0)
  have c4192 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4065; let u1 := hm4091; let u2 := hm4110; hr4119 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4195 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4009; let u2 := hm4021; hr4123 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c4197 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4099; let u1 := of_f (fun u_h => c4195 a0 a1 u_h); let u2 := R.transF1 (R.symm 14 18 u1) u0; c4140 a1 u2 a2
  have c4201 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm3996; let u1 := hm4005; let u2 := hm4008; let u3 := hm4009; let u4 := hm4015; let u5 := hm4021; let u6 := hm4053; let u7 := hm4064; let u8 := hm4074; let u9 := hm4076; let u10 := hm4080; let u11 := hm4089; let u12 := hm4099; let u13 := hm4109; let u14 := hm4110; let u15 := R.transF1 a0 u5; let u16 := R.transF1 (R.symm 14 18 a0) u12; let u17 := R.transF1 a1 u14; let u18 := of_f (fun u_h => c4182 u_h u16 u17); let u19 := R.transF2 (R.symm 7 13 u18) u14; let u20 := of_f (fun u_h => c4197 u15 u_h u19); let u21 := R.transF1 (R.symm 4 20 u20) u11; let u22 := R.transF1 (R.symm 4 20 u20) u0; let u23 := R.transF1 (R.symm 4 20 u20) u1; let u24 := R.transF1 (R.symm 4 20 u20) (R.symmF u6); let u25 := of_f (fun u_h => c4192 u_h u21 u22); let u26 := of_f (fun u_h => c4138 u_h u23 u24); let u27 := R.transF1 (R.symm 0 13 u25) (R.symmF u7); let u28 := R.transF2 u26 u4; let u29 := of_f (fun u_h => c4142 u27 u_h u24); let u30 := R.symm 18 1 (r4_4 hr3993 u8 u28 (R.symmF u27) (R.symmF u9) (R.symmF u2)); R.transC (R.symm 1 18 u30) u29 u3
  have c4202 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4018; let u1 := hm4024; let u2 := hm4036; let u3 := hm4044; let u4 := hm4064; let u5 := hm4065; let u6 := hm4074; let u7 := hm4076; let u8 := hm4077; let u9 := hm4089; let u10 := hm4090; let u11 := hm4091; let u12 := hm4101; let u13 := hm4110; let u14 := hm4120; let u15 := of_t (fun u_h => c4201 u_h a0); let u16 := R.transF1 (R.symm 19 20 a0) u8; let u17 := R.transF1 (R.symm 19 20 a0) u10; let u18 := of_f (fun u_h => c4165 u_h u16 u15); let u19 := of_f (fun u_h => c4146 u_h u17 u15); let u20 := R.transF1 (R.symm 8 18 u19) u0; let u21 := R.transF1 (R.symm 6 18 u18) u14; let u22 := R.transF1 (R.symm 8 18 u19) u1; let u23 := of_f (fun u_h => c4137 u_h u21 u20); let u24 := R.transF1 (R.symm 0 17 u23) (R.symmF u5); let u25 := R.transF1 (R.symm 0 17 u23) (R.symmF u9); let u26 := of_f (fun u_h => c4188 u_h u24 u25); let u27 := R.transF2 (R.symm 2 3 u26) u11; let u28 := R.transF2 (R.symm 2 3 u26) u3; let u29 := of_f (fun u_h => c4130 u27 u22 u_h); let u30 := of_f (fun u_h => c4144 u28 u22 u_h); let u31 := R.trans 0 17 13 u23 (R.symm 13 17 u29); let u32 := R.trans 0 17 9 u23 (R.symm 9 17 u30); let u33 := R.transF2 (R.symm 0 13 u31) u13; let u34 := R.transF2 (R.symm 0 9 u32) u2; c4132 u34 u33 u16
  have c4204 : R.eq 4 14 = true → R.eq 14 18 = false → False := fun a0 _ => let u0 := hm3996; let u1 := hm3997; let u2 := hm4005; let u3 := hm4015; let u4 := hm4018; let u5 := hm4053; let u6 := hm4056; let u7 := hm4064; let u8 := hm4080; let u9 := hm4089; let u10 := hm4101; let u11 := of_t (fun u_h => c4202 u_h); let u12 := R.transF1 (R.symm 4 14 a0) u9; let u13 := R.transF2 (R.symm 4 14 a0) u1; let u14 := R.transF1 (R.symm 4 14 a0) u0; let u15 := R.transF1 (R.symm 4 14 a0) u2; let u16 := R.transF1 (R.symm 4 14 a0) (R.symmF u5); let u17 := of_f (fun u_h => c4186 u_h u12 u14); let u18 := of_f (fun u_h => c4145 u_h u15 u16); let u19 := R.transF2 (R.symm 2 9 u18) u10; let u20 := of_f (fun u_h => c4177 u19 u_h u13); let u21 := R.transF2 (R.symm 2 20 u20) (R.symmF u11); let u22 := of_f (fun u_h => c4176 u19 u21 u_h); let u23 := R.transF1 (R.symm 0 9 u17) (R.symmF u7); let u24 := R.transF2 u18 u3; let u25 := R.transF1 (R.symm 8 18 u22) u4; c4179 u23 u25 u24
  have c4205 : R.eq 4 20 = true → False := fun a0 => let u0 := hm3996; let u1 := hm4005; let u2 := hm4008; let u3 := hm4009; let u4 := hm4015; let u5 := hm4053; let u6 := hm4064; let u7 := hm4074; let u8 := hm4076; let u9 := hm4080; let u10 := hm4089; let u11 := hm4109; let u12 := hm4110; let u13 := R.transF1 (R.symm 4 20 a0) u10; let u14 := R.transF1 (R.symm 4 20 a0) u0; let u15 := R.transF1 (R.symm 4 20 a0) u1; let u16 := R.transF1 (R.symm 4 20 a0) (R.symmF u5); let u17 := of_f (fun u_h => c4192 u_h u13 u14); let u18 := of_f (fun u_h => c4138 u_h u15 u16); let u19 := R.transF1 (R.symm 0 13 u17) (R.symmF u6); let u20 := R.transF2 u18 u4; let u21 := R.symm 18 1 (r4_4 hr3993 u7 u20 (R.symmF u19) (R.symmF u8) (R.symmF u2)); let u22 := of_f (fun u_h => c4142 u19 u_h u16); R.transC (R.symm 1 18 u21) u22 u3
  have c4206 : R.eq 14 18 = false → False := fun a0 => let u0 := of_t (fun u_h => c4205 u_h); let u1 := of_t (fun u_h => c4204 u_h a0); c4195 u1 u0 a0
  have c4227 : R.eq 2 19 = true → False := fun a0 => let u0 := hm4097; let u1 := of_t (fun u_h => c4202 u_h); let u2 := of_t (fun u_h => c4205 u_h); let u3 := R.transF2 (R.symm 2 19 a0) u1; let u4 := R.transF2 (R.symm 2 19 a0) (R.symmF u0); c4177 u4 u3 u2
  exact let u0 := hm4003; let u1 := hm4021; let u2 := hm4043; let u3 := hm4080; let u4 := hm4086; let u5 := hm4099; let u6 := hm4101; let u7 := hm4110; let u8 := of_t (fun u_h => c4205 u_h); let u9 := of_f (fun u_h => c4206 u_h); let u10 := R.transF1 u9 u1; let u11 := R.transF1 (R.symm 14 18 u9) u5; let u12 := R.transF1 (R.symm 14 18 u9) u2; let u13 := of_f (fun u_h => c4197 u10 u8 u_h); let u14 := R.transF2 (R.symm 7 20 u13) (R.symmF u7); let u15 := of_f (fun u_h => c4182 u14 u11 u_h); let u16 := R.transF1 (R.symm 13 19 u15) u0; let u17 := of_t (fun u_h => c4227 u_h); let u18 := of_f (fun u_h => c4151 u_h u17 u16); let u19 := of_f (fun u_h => c4176 u_h u17 u12); R.transC (R.symm 2 9 u18) u19 u6

theorem bad24_36 : ¬ PathGood 2 4 (codeToTourney 7 262181) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 262181 c
  have hm4004 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4026 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4088 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4006 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4041 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm4082 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4005 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4065 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4076 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm3996 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4040 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4035 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4042 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4066 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4099 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm3998 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4101 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4078 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4113 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4037 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4098 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4039 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4043 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4020 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4054 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4093 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4068 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4009 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4075 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4012 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4015 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4077 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4119 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4087 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4102 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4109 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4094 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4025 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 4 3 1 2 rfl
  have hr4027 : R.eq 2 5 = false → R.eq 2 18 = false → R.eq 2 20 = false → R.eq 5 18 = false → R.eq 5 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 1 2 3 6 5 rfl
  have hr4029 : R.eq 18 17 = false → R.eq 18 1 = false → R.eq 18 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 3 6 2 0 1 rfl
  have hr4047 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4048 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4062 : R.eq 19 9 = false → R.eq 19 3 = false → R.eq 19 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 4 3 0 1 rfl
  have hr4069 : R.eq 2 5 = false → R.eq 2 18 = false → R.eq 2 19 = false → R.eq 5 18 = false → R.eq 5 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 1 2 3 6 4 rfl
  have hr4083 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 6 5 4 0 rfl
  have hr4089 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 6 5 4 1 rfl
  have hr4090 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4097 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4106 : R.eq 0 2 = false → R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 5 = false → R.eq 2 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 0 1 2 3 6 rfl
  have hr4107 : R.eq 14 7 = false → R.eq 14 2 = false → R.eq 14 5 = false → R.eq 7 2 = false → R.eq 7 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 5 4 1 2 3 rfl
  have hr4108 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 5 4 3 1 2 rfl
  have hr4110 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 4 = false → R.eq 8 5 = false → R.eq 8 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 6 4 2 3 1 rfl
  have hr4116 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr4120 : R.eq 5 18 = false → R.eq 5 20 = false → R.eq 5 14 = false → R.eq 18 20 = false → R.eq 18 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 2 3 6 5 4 rfl
  have hr4122 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 3 = false → R.eq 8 5 = false → R.eq 8 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 4 2 3 0 rfl
  have hr3993 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr4057 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 8 = false → R.eq 18 19 = false → R.eq 18 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 3 6 4 2 rfl
  have hr4007 : R.eq 9 3 = false → R.eq 9 0 = false → R.eq 9 2 = false → R.eq 3 0 = false → R.eq 3 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 4 3 0 1 2 rfl
  have hr3999 : R.eq 9 4 = false → R.eq 9 2 = false → R.eq 9 1 = false → R.eq 4 2 = false → R.eq 4 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 4 3 1 2 0 rfl
  have hr4033 : R.eq 5 18 = false → R.eq 5 19 = false → R.eq 5 6 = false → R.eq 18 19 = false → R.eq 18 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 2 3 6 4 0 rfl
  have hr4003 : R.eq 14 8 = false → R.eq 14 5 = false → R.eq 14 4 = false → R.eq 8 5 = false → R.eq 8 4 = false → R.eq 5 4 = false → False := hr4_of hnorain 5 4 2 3 1 rfl
  have c4132 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4026; let u2 := hm4088; hr4025 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4133 : R.eq 2 18 = false → R.eq 2 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4041; let u2 := hm4082; hr4027 u2 a0 a1 u1 a2 u0
  have c4134 : R.eq 0 17 = false → R.eq 0 18 = false → R.eq 1 18 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4065; let u2 := hm4076; hr4029 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4140 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4006; let u2 := hm4040; hr4047 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4141 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4026; let u2 := hm4035; hr4048 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4152 : R.eq 0 9 = false → R.eq 0 19 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4042; let u1 := hm4066; let u2 := hm4088; hr4062 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4155 : R.eq 2 18 = false → R.eq 2 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4041; let u1 := hm4082; let u2 := hm4099; hr4069 u1 a0 a1 u0 a2 u2
  have c4164 : R.eq 6 18 = false → R.eq 6 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm3998; let u2 := hm4006; hr4083 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4168 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4006; let u2 := hm4101; hr4089 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4169 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4078; let u2 := hm4113; hr4090 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4174 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4037; let u1 := hm4065; let u2 := hm4098; hr4097 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4178 : R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4041; let u2 := hm4082; hr4106 u0 a0 a1 u2 a2 u1
  have c4179 : R.eq 2 14 = false → R.eq 5 7 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4043; let u1 := hm4082; let u2 := hm4101; hr4107 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4180 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4026; let u2 := hm4035; hr4108 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4181 : R.eq 4 8 = false → R.eq 4 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4054; let u2 := hm4093; hr4110 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4186 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4042; let u2 := hm4066; hr4116 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4189 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4006; let u2 := hm4041; hr4120 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c4191 : R.eq 3 8 = false → R.eq 3 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4068; let u2 := hm4093; hr4122 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4194 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm3996; let u1 := hm4009; let u2 := hm4020; let u3 := hm4040; let u4 := hm4041; let u5 := hm4054; let u6 := hm4075; let u7 := hm4078; let u8 := hm4082; let u9 := hm4088; let u10 := hm4093; let u11 := hm4099; let u12 := hm4113; let u13 := R.transF1 a0 u4; let u14 := R.transF1 (R.symm 19 20 a1) u10; let u15 := R.symm 20 5 (r4_2 hr3993 (R.symmF u0) (R.symmF u14) (R.symmF u3) (R.symmF u13) (R.symmF u2)); let u16 := R.transF1 (R.symm 5 20 u15) u8; let u17 := R.transF1 (R.symm 5 20 u15) u5; let u18 := of_f (fun u_h => c4169 u_h u16 u17); let u19 := R.transF2 (R.symm 2 13 u18) u6; let u20 := R.transF1 a0 u19; let u21 := of_f (fun u_h => c4179 u20 u_h u13); let u22 := R.transF2 (R.symm 5 7 u21) u1; let u23 := of_f (fun u_h => c4155 u19 u_h u22); let u24 := R.trans 13 2 19 (R.symm 2 13 u18) u23; let u25 := R.transF1 u24 u9; let u26 := R.transF1 (R.symm 13 19 u24) u7; let u27 := R.transF2 (R.symm 2 13 u18) (R.symmF u25); let u28 := of_f (fun u_h => c4181 u_h u26 u22); let u29 := of_f (fun u_h => c4180 u27 u20 u_h); R.transC (R.symm 4 8 u28) u29 u3
  have c4195 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4009; let u1 := hm4012; let u2 := hm4015; let u3 := hm4043; let u4 := hm4065; let u5 := hm4076; let u6 := hm4077; let u7 := hm4093; let u8 := hm4101; let u9 := hm4119; let u10 := of_t (fun u_h => c4194 u_h a0); let u11 := R.transF1 (R.symm 19 20 a0) u6; let u12 := R.transF1 (R.symm 19 20 a0) u7; let u13 := R.transF1 (R.symm 19 20 a0) u0; let u14 := of_f (fun u_h => c4140 u_h u12 u10); let u15 := of_f (fun u_h => c4164 u_h u11 u10); let u16 := of_f (fun u_h => c4168 u_h u13 u10); let u17 := R.transF1 (R.symm 8 18 u14) u2; let u18 := R.transF1 (R.symm 6 18 u15) u9; let u19 := R.transF1 (R.symm 7 18 u16) u3; let u20 := of_f (fun u_h => c4178 u_h u18 u19); let u21 := of_f (fun u_h => c4134 u_h u18 u17); R.transC (R.symm 0 5 u20) u21 u1
  have c4196 : R.eq 5 20 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4054; let u1 := hm4075; let u2 := hm4082; let u3 := hm4099; let u4 := hm4113; let u5 := of_t (fun u_h => c4195 u_h); let u6 := R.transF2 (R.symm 5 20 a0) (R.symmF u5); let u7 := R.transF1 (R.symm 5 20 a0) u2; let u8 := R.transF1 (R.symm 5 20 a0) u0; let u9 := of_f (fun u_h => c4169 u_h u7 u8); let u10 := R.transF2 (R.symm 2 13 u9) u1; let u11 := R.transF2 (R.symm 2 13 u9) a1; c4155 u10 u11 u6
  have c4197 : R.eq 8 20 = false → R.eq 5 20 = false → R.eq 14 18 = false → False := fun a0 a1 _ => let u0 := hm3996; let u1 := hm4020; let u2 := hm4039; let u3 := hm4040; let u4 := hm4041; let u5 := hm4054; let u6 := hm4068; let u7 := hm4082; let u8 := hm4087; let u9 := hm4098; let u10 := hm4102; let u11 := hm4109; let u12 := R.symm 14 5 (r4_4 hr3993 (R.symmF u0) (R.symmF a0) (R.symmF a1) (R.symmF u3) (R.symmF u1)); let u13 := R.transF1 (R.symm 5 14 u12) u7; let u14 := R.transF1 (R.symm 5 14 u12) u5; let u15 := of_f (fun u_h => c4180 u_h u13 u14); let u16 := R.transF1 (R.symm 2 9 u15) u2; let u17 := R.transF2 (R.symm 2 9 u15) u10; let u18 := of_f (fun u_h => c4133 u17 u_h a1); let u19 := R.transF1 (R.symm 2 20 u18) u2; let u20 := R.transF1 (R.symm 5 14 u12) u6; let u21 := R.transF1 (R.symm 5 14 u12) (R.symmF u11); let u22 := of_f (fun u_h => c4186 u16 u_h u20); let u23 := R.transF1 (R.symm 2 20 u18) u8; let u24 := of_f (fun u_h => c4174 u_h u19 u23); R.transC (R.symm 0 12 u24) u22 u21
  have c4198 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4006; let u1 := hm4075; let u2 := hm4093; let u3 := hm4099; let u4 := hm4113; let u5 := of_t (fun u_h => c4196 u_h a0); let u6 := of_f (fun u_h => c4197 u_h u5 a1); let u7 := R.transF2 (R.symm 8 20 u6) (R.symmF u4); let u8 := R.symm 18 8 (r4_4 hr4057 u1 a0 (R.symmF u7) u3 (R.symmF u2)); R.transC (R.symm 8 18 u8) u6 u0
  have c4199 : R.eq 5 20 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4015; let u2 := hm4039; let u3 := hm4041; let u4 := hm4054; let u5 := hm4066; let u6 := hm4078; let u7 := hm4082; let u8 := hm4088; let u9 := hm4094; let u10 := hm4098; let u11 := hm4102; let u12 := hm4109; let u13 := of_f (fun u_h => c4198 u_h a1); let u14 := R.transF1 (R.symm 13 19 u13) u9; let u15 := R.transF1 (R.symm 13 19 u13) u6; let u16 := of_f (fun u_h => c4197 u_h a0 a1); let u17 := of_f (fun u_h => c4189 u_h a0 a1); let u18 := R.transF1 (R.symm 8 20 u16) u1; let u19 := R.transF1 (R.symm 5 14 u17) u7; let u20 := R.transF1 (R.symm 5 14 u17) u4; let u21 := of_f (fun u_h => c4180 u_h u19 u20); let u22 := R.transF2 (R.symm 2 9 u21) u11; let u23 := of_f (fun u_h => c4133 u22 u_h a0); let u24 := R.transF1 (R.symm 2 20 u23) (R.symmF u0); let u25 := R.transF1 u16 u24; let u26 := of_f (fun u_h => c4181 u25 u15 u_h); let u27 := R.transF1 (R.symm 2 9 u21) u2; let u28 := R.transF1 (R.symm 2 20 u23) u2; let u29 := R.transF1 (R.symm 5 19 u26) (R.symmF u12); let u30 := of_f (fun u_h => c4152 u27 u_h u14); let u31 := of_f (fun u_h => c4174 u_h u28 u18); R.transC (R.symm 0 12 u31) u30 u29
  have c4200 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4004; let u1 := hm4015; let u2 := hm4026; let u3 := hm4039; let u4 := hm4042; let u5 := hm4054; let u6 := hm4065; let u7 := hm4066; let u8 := hm4078; let u9 := hm4082; let u10 := hm4087; let u11 := hm4088; let u12 := hm4094; let u13 := hm4113; let u14 := of_t (fun u_h => c4195 u_h); let u15 := of_f (fun u_h => c4198 u_h a0); let u16 := R.transF1 (R.symm 13 19 u15) u12; let u17 := R.transF1 u15 u11; let u18 := R.transF1 (R.symm 13 19 u15) u8; let u19 := of_f (fun u_h => c4199 u_h a0); let u20 := R.transF2 (R.symm 5 20 u19) (R.symmF u14); let u21 := R.transF1 (R.symm 5 20 u19) u9; let u22 := R.transF1 (R.symm 5 20 u19) u5; let u23 := of_f (fun u_h => c4181 u_h u18 u20); let u24 := of_f (fun u_h => c4191 u_h u16 u20); let u25 := of_f (fun u_h => c4169 u_h u21 u22); let u26 := R.transF1 (R.symm 4 8 u23) u0; let u27 := R.transF1 u24 u26; let u28 := R.transF2 (R.symm 2 13 u25) (R.symmF u17); let u29 := R.symm 9 0 (r4_1 hr4007 (R.symmF u4) (R.symmF u28) (R.symmF u7) (R.symmF u27) u3); let u30 := R.transF1 u23 u1; let u31 := R.symm 9 1 (r4_2 hr3999 (R.symmF u2) (R.symmF u28) (R.symmF u0) (R.symmF u30) (R.symmF u10)); R.transC u29 (R.symm 1 9 u31) u6
  have c4210 : R.eq 5 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4004; let u2 := hm4039; let u3 := hm4040; let u4 := hm4041; let u5 := hm4042; let u6 := hm4054; let u7 := hm4066; let u8 := hm4077; let u9 := hm4078; let u10 := hm4082; let u11 := hm4088; let u12 := hm4094; let u13 := hm4099; let u14 := hm4113; let u15 := hm4119; let u16 := of_t (fun u_h => c4195 u_h); let u17 := of_f (fun u_h => c4200 u_h); let u18 := R.transF1 (R.symm 14 18 u17) u0; let u19 := of_f (fun u_h => c4196 a0 u_h); let u20 := R.transF1 (R.symm 13 19 u19) u9; let u21 := R.transF2 (R.symm 5 20 a0) (R.symmF u16); let u22 := of_f (fun u_h => c4181 u_h u20 u21); let u23 := R.transF1 (R.symm 5 20 a0) u10; let u24 := R.transF1 (R.symm 5 20 a0) u6; let u25 := R.transF1 (R.symm 13 19 u19) u12; let u26 := R.transF1 u19 u11; let u27 := r4_2 hr4033 u4 u21 u13 (R.symmF u18) (R.symmF u8); let u28 := of_f (fun u_h => c4191 u_h u25 u21); let u29 := R.transF2 (R.symm 4 8 u22) u3; let u30 := R.transF1 (R.symm 4 8 u22) u1; let u31 := of_f (fun u_h => c4169 u_h u23 u24); let u32 := R.transF1 u27 u15; let u33 := R.transF1 u28 u30; let u34 := of_f (fun u_h => c4141 u29 u24 u_h); let u35 := R.transF2 (R.symm 2 13 u31) (R.symmF u26); let u36 := R.transF1 (R.symm 5 20 a0) u32; let u37 := R.symm 9 0 (r4_1 hr4007 (R.symmF u5) (R.symmF u35) (R.symmF u7) (R.symmF u33) u2); R.transC u37 u34 u36
  have c4223 : R.eq 4 14 = true → False := fun a0 => let u0 := hm3996; let u1 := hm4004; let u2 := hm4009; let u3 := hm4020; let u4 := hm4040; let u5 := hm4041; let u6 := hm4075; let u7 := hm4078; let u8 := hm4093; let u9 := hm4099; let u10 := hm4113; let u11 := of_f (fun u_h => c4200 u_h); let u12 := R.transF1 (R.symm 14 18 u11) u4; let u13 := R.transF1 u11 u5; let u14 := of_t (fun u_h => c4210 u_h); let u15 := R.symm 20 8 (r4_1 hr3993 (R.symmF u0) (R.symmF u14) (R.symmF u4) (R.symmF u13) (R.symmF u3)); let u16 := R.transF2 (R.symm 8 20 u15) (R.symmF u10); let u17 := r4_1 hr4057 u6 (R.symmF u16) u9 (R.symmF u12) (R.symmF u8); let u18 := R.transF1 (R.symm 13 19 u17) u7; let u19 := R.transF2 (R.symm 4 14 a0) u0; let u20 := R.transF1 u15 u19; let u21 := R.transF1 (R.symm 4 14 a0) u1; let u22 := of_f (fun u_h => c4181 u20 u18 u_h); let u23 := of_f (fun u_h => c4179 u21 u_h u13); R.transC (R.symm 5 7 u23) u22 u2
  exact let u0 := hm3996; let u1 := hm4004; let u2 := hm4020; let u3 := hm4026; let u4 := hm4040; let u5 := hm4041; let u6 := hm4054; let u7 := hm4075; let u8 := hm4078; let u9 := hm4082; let u10 := hm4088; let u11 := hm4093; let u12 := hm4099; let u13 := hm4102; let u14 := hm4113; let u15 := of_f (fun u_h => c4200 u_h); let u16 := R.transF1 (R.symm 14 18 u15) u4; let u17 := R.transF1 u15 u5; let u18 := of_t (fun u_h => c4210 u_h); let u19 := R.symm 20 8 (r4_1 hr3993 (R.symmF u0) (R.symmF u18) (R.symmF u4) (R.symmF u17) (R.symmF u2)); let u20 := R.transF2 (R.symm 8 20 u19) (R.symmF u14); let u21 := r4_1 hr4057 u7 (R.symmF u20) u12 (R.symmF u16) (R.symmF u11); let u22 := R.transF1 (R.symm 13 19 u21) u8; let u23 := of_t (fun u_h => c4223 u_h); let u24 := R.symm 8 4 (r4_4 hr4003 (R.symmF u4) (R.symmF u17) (R.symmF u23) (R.symmF u2) (R.symmF u6)); let u25 := R.trans 4 8 20 u24 u19; let u26 := R.transF1 (R.symm 4 20 u25) u1; let u27 := of_f (fun u_h => c4133 u_h u26 u18); let u28 := R.transF2 (R.symm 2 18 u27) u12; let u29 := R.transF2 (R.symm 2 18 u27) (R.symmF u13); c4132 u29 u28 u22

theorem bad24_37 : ¬ PathGood 2 4 (codeToTourney 7 262188) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 262188 c
  have hm4017 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4053 : R.eq 3 18 = false := hm2_of hnomono 0 3 6 rfl
  have hm4090 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4032 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4112 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4135 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4007 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4121 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4019 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4118 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4001 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4050 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4064 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm3999 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4057 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4103 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4054 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4072 : R.eq 16 18 = false := R.symmF (hm2_of hnomono 3 6 1 rfl)
  have hm4123 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4039 : R.eq 15 18 = false := R.symmF (hm2_of hnomono 3 6 0 rfl)
  have hm4107 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4069 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm4071 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4108 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4111 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4005 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4030 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4000 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm4098 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4014 : R.eq 3 15 = false := R.symmF (hm2_of hnomono 6 0 3 rfl)
  have hm4066 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4117 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4127 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4148 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4038 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4096 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4099 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4100 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4132 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hr4023 : R.eq 0 3 = false → R.eq 0 18 = false → R.eq 0 20 = false → R.eq 3 18 = false → R.eq 3 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 1 0 3 6 5 rfl
  have hr4034 : R.eq 19 8 = false → R.eq 19 1 = false → R.eq 19 3 = false → R.eq 8 1 = false → R.eq 8 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 6 4 2 0 3 rfl
  have hr4042 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 3 = false → R.eq 7 0 = false → R.eq 7 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 5 4 1 0 3 rfl
  have hr4055 : R.eq 3 18 = false → R.eq 3 19 = false → R.eq 3 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 0 3 6 4 1 rfl
  have hr4063 : R.eq 18 19 = false → R.eq 18 7 = false → R.eq 18 0 = false → R.eq 19 7 = false → R.eq 19 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 3 6 4 1 0 rfl
  have hr4076 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4085 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 5 = false → R.eq 11 2 = false → R.eq 11 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 6 5 1 2 3 rfl
  have hr4088 : R.eq 9 18 = false → R.eq 9 16 = false → R.eq 9 2 = false → R.eq 18 16 = false → R.eq 18 2 = false → R.eq 16 2 = false → False := hr4_of hnorain 4 3 6 1 2 rfl
  have hr4089 : R.eq 14 9 = false → R.eq 14 18 = false → R.eq 14 15 = false → R.eq 9 18 = false → R.eq 9 15 = false → R.eq 18 15 = false → False := hr4_of hnorain 5 4 3 6 0 rfl
  have hr4102 : R.eq 18 16 = false → R.eq 18 2 = false → R.eq 18 1 = false → R.eq 16 2 = false → R.eq 16 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 3 6 1 2 0 rfl
  have hr4109 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 6 5 4 1 rfl
  have hr4113 : R.eq 7 2 = false → R.eq 7 5 = false → R.eq 7 18 = false → R.eq 2 5 = false → R.eq 2 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 4 1 2 3 6 rfl
  have hr4114 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 4 3 1 0 rfl
  have hr4122 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 3 = false → R.eq 14 6 = false → R.eq 14 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 6 5 4 0 3 rfl
  have hr4141 : R.eq 11 2 = false → R.eq 11 1 = false → R.eq 11 3 = false → R.eq 2 1 = false → R.eq 2 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 5 1 2 0 3 rfl
  have hr3995 : R.eq 0 3 = false → R.eq 0 18 = false → R.eq 0 19 = false → R.eq 3 18 = false → R.eq 3 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 1 0 3 6 4 rfl
  have hr3996 : R.eq 3 18 = false → R.eq 3 20 = false → R.eq 3 14 = false → R.eq 18 20 = false → R.eq 18 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 0 3 6 5 4 rfl
  have hr4059 : R.eq 14 9 = false → R.eq 14 18 = false → R.eq 14 16 = false → R.eq 9 18 = false → R.eq 9 16 = false → R.eq 18 16 = false → False := hr4_of hnorain 5 4 3 6 1 rfl
  have hr4029 : R.eq 12 5 = false → R.eq 12 18 = false → R.eq 12 15 = false → R.eq 5 18 = false → R.eq 5 15 = false → R.eq 18 15 = false → False := hr4_of hnorain 5 2 3 6 0 rfl
  have hr4003 : R.eq 18 20 = false → R.eq 18 11 = false → R.eq 18 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 3 6 5 1 0 rfl
  have hr4083 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr4018 : R.eq 13 18 = false → R.eq 13 16 = false → R.eq 13 2 = false → R.eq 18 16 = false → R.eq 18 2 = false → R.eq 16 2 = false → False := hr4_of hnorain 5 3 6 1 2 rfl
  have c4152 : R.eq 0 18 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4053; let u2 := hm4090; hr4023 u2 a0 a1 u1 a2 u0
  have c4158 : R.eq 1 19 = false → R.eq 3 8 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4112; let u2 := hm4135; hr4034 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4160 : R.eq 0 14 = false → R.eq 3 7 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4090; let u2 := hm4121; hr4042 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4168 : R.eq 3 7 = false → R.eq 3 19 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4053; let u2 := hm4118; hr4055 u1 a1 a0 u2 (R.symmF a2) (R.symmF u0)
  have c4172 : R.eq 0 18 = false → R.eq 0 19 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4019; let u2 := hm4118; hr4063 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4179 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4050; let u2 := hm4064; hr4076 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4185 : R.eq 2 20 = false → R.eq 5 11 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4057; let u2 := hm4103; hr4085 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4187 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4054; let u1 := hm4072; let u2 := hm4123; hr4088 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4188 : R.eq 9 15 = false → R.eq 14 15 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4064; let u2 := hm4123; hr4089 (R.symmF u1) a2 a1 u2 a0 (R.symmF u0)
  have c4195 : R.eq 1 16 = false → R.eq 1 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4054; let u1 := hm4072; let u2 := hm4107; hr4102 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4199 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4017; let u2 := hm4121; hr4109 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4201 : R.eq 2 18 = false → R.eq 5 7 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4069; let u1 := hm4071; let u2 := hm4103; hr4113 (R.symmF u1) (R.symmF a1) a2 u2 a0 u0
  have c4202 : R.eq 0 9 = false → R.eq 0 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4108; let u2 := hm4111; hr4114 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4207 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4005; let u2 := hm4030; hr4122 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4222 : R.eq 1 11 = false → R.eq 2 3 = false → R.eq 3 11 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4107; let u2 := hm4135; hr4141 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c4229 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4019; let u2 := hm4053; let u3 := hm4090; let u4 := hm4098; let u5 := hm4108; let u6 := hm4111; let u7 := hm4121; let u8 := R.transF1 (R.symm 19 20 a1) u5; let u9 := R.transF1 (R.symm 19 20 a1) u1; let u10 := R.transF1 a0 u2; let u11 := R.transF1 (R.symm 19 20 a1) u4; let u12 := of_f (fun u_h => c4207 u10 u_h u11); let u13 := R.transF1 (R.symm 3 20 u12) (R.symmF u0); let u14 := of_f (fun u_h => c4179 u_h u13 u8); let u15 := R.transF1 (R.symm 4 14 u14) u6; let u16 := of_f (fun u_h => c4160 u15 u_h u10); R.transC (R.symm 3 7 u16) u12 u9
  have c4230 : R.eq 4 14 = true → R.eq 3 7 = false → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4090; let u2 := hm4111; let u3 := hm4121; let u4 := R.transF1 (R.symm 4 14 a0) u2; let u5 := R.transF1 (R.symm 4 14 a0) u0; c4160 u4 a1 u5
  have c4231 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4007; let u2 := hm4019; let u3 := hm4053; let u4 := hm4090; let u5 := hm4108; let u6 := hm4111; let u7 := hm4121; let u8 := of_t (fun u_h => c4229 u_h a0); let u9 := R.transF1 (R.symm 19 20 a0) u5; let u10 := R.transF1 (R.symm 19 20 a0) u2; let u11 := of_f (fun u_h => c4199 u_h u10 u8); let u12 := R.transF1 (R.symm 7 18 u11) u1; let u13 := R.transF1 u11 u3; let u14 := of_t (fun u_h => c4230 u_h u13); let u15 := of_f (fun u_h => c4179 u14 u_h u9); let u16 := R.transF1 (R.symm 4 20 u15) u0; let u17 := of_f (fun u_h => c4152 u12 u_h u16); R.transC u17 (R.symm 4 20 u15) u6
  have c4233 : R.eq 3 20 = false → R.eq 7 18 = true → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4001; let u2 := hm4007; let u3 := hm4014; let u4 := hm4017; let u5 := hm4039; let u6 := hm4053; let u7 := hm4064; let u8 := hm4066; let u9 := hm4069; let u10 := hm4071; let u11 := hm4072; let u12 := hm4090; let u13 := hm4103; let u14 := hm4107; let u15 := hm4117; let u16 := hm4118; let u17 := hm4121; let u18 := hm4123; let u19 := hm4127; let u20 := hm4135; let u21 := hm4148; let u22 := of_t (fun u_h => c4231 u_h); let u23 := R.transF1 (R.symm 7 18 a1) u2; let u24 := of_f (fun u_h => c4152 u23 u_h a0); let u25 := R.transF2 (R.symm 0 20 u24) (R.symmF u22); let u26 := r4_4 hr3995 u12 u23 u25 u6 u16; let u27 := R.transF1 (R.symm 7 18 a1) u10; let u28 := R.transF1 (R.symm 7 18 a1) (R.symmF u17); let u29 := R.transF2 (R.symm 0 20 u24) (R.symmF u8); let u30 := R.transF1 (R.symm 3 19 u26) (R.symmF u0); let u31 := of_f (fun u_h => c4202 u_h u25 u30); let u32 := r4_2 hr3996 u6 a0 u4 (R.symmF u28) (R.symmF u1); let u33 := R.transF2 u31 u21; let u34 := R.transF2 u31 u29; let u35 := R.transF1 (R.symm 3 14 u32) u20; let u36 := R.transF2 u32 u3; let u37 := r4_2 hr4059 (R.symmF u7) u28 u18 u33 (R.symmF u11); let u38 := of_f (fun u_h => c4187 u_h u27 u33); let u39 := of_f (fun u_h => c4188 u_h u36 u28); let u40 := R.transF1 (R.symm 14 16 u37) u35; let u41 := R.transF1 (R.symm 2 9 u38) (R.symmF u13); let u42 := R.transF1 (R.symm 9 15 u39) u41; let u43 := R.transF1 (R.symm 9 15 u39) (R.symmF u34); let u44 := of_f (fun u_h => c4195 u40 u_h u27); let u45 := r4_1 hr4029 (R.symmF u19) u43 u9 u42 (R.symmF u5); R.transC u44 (R.symm 12 18 u45) u15
  have c4234 : R.eq 7 18 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4000; let u2 := hm4007; let u3 := hm4017; let u4 := hm4038; let u5 := hm4053; let u6 := hm4054; let u7 := hm4057; let u8 := hm4069; let u9 := hm4072; let u10 := hm4090; let u11 := hm4096; let u12 := hm4099; let u13 := hm4100; let u14 := hm4103; let u15 := hm4111; let u16 := hm4112; let u17 := hm4118; let u18 := hm4132; let u19 := hm4135; let u20 := hm4148; let u21 := of_t (fun u_h => c4231 u_h); let u22 := R.transF1 (R.symm 7 18 a0) u2; let u23 := of_f (fun u_h => c4233 u_h a0); let u24 := R.transF1 (R.symm 3 20 u23) u10; let u25 := R.transF2 (R.symm 3 20 u23) (R.symmF u21); let u26 := R.transF1 (R.symm 3 20 u23) (R.symmF u1); let u27 := R.transF2 (R.symm 3 20 u23) (R.symmF u7); let u28 := R.symm 18 11 (r4_1 hr4003 u3 (R.symmF u22) (R.symmF u7) (R.symmF u24) (R.symmF u13)); let u29 := R.symm 13 0 (r4_4 hr4083 (R.symmF u18) (R.symmF u26) (R.symmF u24) (R.symmF u12) (R.symmF u15)); let u30 := R.transF1 (R.symm 11 18 u28) u0; let u31 := r4_2 hr3995 u10 u22 u5 u25 u17; let u32 := R.transF1 (R.symm 0 19 u31) (R.symmF u13); let u33 := R.transF2 (R.symm 3 20 u23) (R.symmF u18); let u34 := R.transF1 u28 u8; let u35 := R.transF2 u29 u20; let u36 := R.symm 13 2 (r4_2 hr4018 u11 u35 (R.symmF u9) (R.symmF u30) (R.symmF u6)); let u37 := R.transF2 (R.symm 2 13 u36) u18; let u38 := R.transF2 (R.symm 2 13 u36) (R.symmF u33); let u39 := of_f (fun u_h => c4222 u_h u38 u27); let u40 := R.transF2 (R.symm 1 11 u39) u32; let u41 := of_f (fun u_h => c4158 u40 u_h u25); let u42 := R.transF2 (R.symm 3 8 u41) (R.symmF u4); let u43 := of_f (fun u_h => c4185 u37 u34 u_h); R.transC u23 (R.symm 5 20 u43) u42
  have c4235 : R.eq 3 20 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4000; let u2 := hm4017; let u3 := hm4038; let u4 := hm4057; let u5 := hm4071; let u6 := hm4090; let u7 := hm4096; let u8 := hm4099; let u9 := hm4100; let u10 := hm4111; let u11 := hm4112; let u12 := hm4118; let u13 := hm4132; let u14 := hm4135; let u15 := of_t (fun u_h => c4231 u_h); let u16 := of_t (fun u_h => c4234 u_h); let u17 := R.transF1 (R.symm 3 20 a0) u6; let u18 := R.transF2 (R.symm 3 20 a0) (R.symmF u15); let u19 := R.transF1 (R.symm 3 20 a0) (R.symmF u1); let u20 := R.symm 13 0 (r4_4 hr4083 (R.symmF u13) (R.symmF u19) (R.symmF u17) (R.symmF u8) (R.symmF u10)); let u21 := R.transF2 (R.symm 0 13 u20) u7; let u22 := of_f (fun u_h => c4172 u21 u_h u16); let u23 := R.transF2 (R.symm 3 20 a0) (R.symmF u4); let u24 := of_f (fun u_h => c4168 u_h u18 u16); let u25 := R.symm 18 11 (r4_1 hr4003 u2 (R.symmF u21) (R.symmF u4) (R.symmF u17) (R.symmF u9)); let u26 := R.transF1 (R.symm 0 19 u22) (R.symmF u9); let u27 := R.transF1 u24 u5; let u28 := R.transF1 (R.symm 11 18 u25) u0; let u29 := of_f (fun u_h => c4222 u_h u27 u23); let u30 := of_f (fun u_h => c4201 u28 u_h u16); let u31 := R.transF2 (R.symm 1 11 u29) u26; let u32 := R.trans 3 7 5 u24 (R.symm 5 7 u30); let u33 := of_f (fun u_h => c4158 u31 u_h u18); R.transC (R.symm 3 5 u32) u33 u3
  have c4236 : R.eq 0 20 = false → False := fun a0 => let u0 := hm4053; let u1 := hm4090; let u2 := hm4096; let u3 := hm4099; let u4 := hm4111; let u5 := hm4118; let u6 := hm4123; let u7 := hm4132; let u8 := of_t (fun u_h => c4231 u_h); let u9 := of_t (fun u_h => c4235 u_h); let u10 := of_f (fun u_h => c4152 u_h a0 u9); let u11 := R.transF2 (R.symm 0 18 u10) u5; let u12 := R.transF2 (R.symm 0 18 u10) (R.symmF u2); let u13 := R.transF2 (R.symm 0 18 u10) (R.symmF u6); let u14 := R.symm 20 4 (r4_1 hr4083 (R.symmF u7) (R.symmF a0) (R.symmF u3) (R.symmF u12) (R.symmF u4)); let u15 := of_f (fun u_h => c4202 u13 u11 u_h); R.transC (R.symm 4 19 u15) u14 u8
  exact let u0 := hm4017; let u1 := hm4118; let u2 := of_t (fun u_h => c4231 u_h); let u3 := of_t (fun u_h => c4234 u_h); let u4 := of_f (fun u_h => c4236 u_h); let u5 := R.transF2 (R.symm 0 20 u4) (R.symmF u2); let u6 := R.transF2 (R.symm 0 20 u4) (R.symmF u0); c4172 u6 u5 u3

theorem bad24_38 : ¬ PathGood 2 4 (codeToTourney 7 262244) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 262244 c
  have hm3996 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4066 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4131 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4006 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4042 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4115 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4024 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4061 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4008 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4121 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4128 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4067 : R.eq 16 18 = false := R.symmF (hm2_of hnomono 3 6 1 rfl)
  have hm4102 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4163 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm3995 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4050 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4026 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4132 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4134 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm4032 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4063 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm4092 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4104 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4145 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4058 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4095 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4139 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4007 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4103 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm3997 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4016 : R.eq 6 10 = false := R.symmF (hm2_of hnomono 5 0 4 rfl)
  have hm4011 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4075 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4110 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4045 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4056 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4105 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4114 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4151 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4020 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4064 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4127 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4122 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4124 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4022 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 5 4 1 2 rfl
  have hr4041 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 4 3 1 2 rfl
  have hr4060 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4070 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4073 : R.eq 18 19 = false → R.eq 18 8 = false → R.eq 18 1 = false → R.eq 19 8 = false → R.eq 19 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 3 6 4 2 0 rfl
  have hr4078 : R.eq 13 18 = false → R.eq 13 16 = false → R.eq 13 0 = false → R.eq 18 16 = false → R.eq 18 0 = false → R.eq 16 0 = false → False := hr4_of hnorain 5 3 6 1 0 rfl
  have hr4084 : R.eq 18 20 = false → R.eq 18 11 = false → R.eq 18 2 = false → R.eq 20 11 = false → R.eq 20 2 = false → R.eq 11 2 = false → False := hr4_of hnorain 3 6 5 1 2 rfl
  have hr4088 : R.eq 1 6 = false → R.eq 1 9 = false → R.eq 1 18 = false → R.eq 6 9 = false → R.eq 6 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 2 0 4 3 6 rfl
  have hr4109 : R.eq 6 8 = false → R.eq 6 5 = false → R.eq 6 18 = false → R.eq 8 5 = false → R.eq 8 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 0 4 2 3 6 rfl
  have hr4117 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4118 : R.eq 20 12 = false → R.eq 20 5 = false → R.eq 20 3 = false → R.eq 12 5 = false → R.eq 12 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 5 2 3 0 rfl
  have hr4126 : R.eq 18 17 = false → R.eq 18 1 = false → R.eq 18 6 = false → R.eq 17 1 = false → R.eq 17 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 3 6 2 0 4 rfl
  have hr4136 : R.eq 20 10 = false → R.eq 20 6 = false → R.eq 20 9 = false → R.eq 10 6 = false → R.eq 10 9 = false → R.eq 6 9 = false → False := hr4_of hnorain 6 5 0 4 3 rfl
  have hr4155 : R.eq 10 6 = false → R.eq 10 8 = false → R.eq 10 5 = false → R.eq 6 8 = false → R.eq 6 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 5 0 4 2 3 rfl
  have hr3993 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr3992 : R.eq 13 18 = false → R.eq 13 17 = false → R.eq 13 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 5 3 6 2 0 rfl
  have hr4081 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 8 = false → R.eq 18 19 = false → R.eq 18 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 3 6 4 2 rfl
  have hr4025 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 6 = false → R.eq 12 1 = false → R.eq 12 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 6 5 2 0 4 rfl
  have hr4002 : R.eq 5 18 = false → R.eq 5 19 = false → R.eq 5 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 2 3 6 4 1 rfl
  have hr4003 : R.eq 13 3 = false → R.eq 13 6 = false → R.eq 13 7 = false → R.eq 3 6 = false → R.eq 3 7 = false → R.eq 6 7 = false → False := hr4_of hnorain 5 3 0 4 1 rfl
  have c4167 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4066; let u2 := hm4131; hr4022 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4174 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4042; let u2 := hm4115; hr4041 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4184 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4024; let u2 := hm4061; hr4060 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4189 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4008; let u2 := hm4061; hr4070 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4192 : R.eq 1 18 = false → R.eq 1 19 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4121; let u2 := hm4128; hr4073 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4195 : R.eq 0 13 = false → R.eq 0 18 = false → R.eq 13 16 = false → False := fun a0 a1 a2 => let u0 := hm4067; let u1 := hm4102; let u2 := hm4163; hr4078 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4199 : R.eq 2 18 = false → R.eq 2 20 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm3995; let u1 := hm4008; let u2 := hm4050; hr4084 u1 (R.symmF a2) (R.symmF a0) (R.symmF u2) (R.symmF a1) (R.symmF u0)
  have c4203 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4026; let u1 := hm4132; let u2 := hm4134; hr4088 u0 a0 a1 u2 a2 u1
  have c4218 : R.eq 5 6 = false → R.eq 6 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4063; let u2 := hm4092; hr4109 u2 (R.symmF a0) a1 (R.symmF u0) a2 u1
  have c4223 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4104; let u2 := hm4145; hr4117 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4224 : R.eq 3 12 = false → R.eq 3 20 = false → R.eq 5 20 = false → False := fun a0 a1 a2 => let u0 := hm4058; let u1 := hm4095; let u2 := hm4139; hr4118 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4228 : R.eq 1 18 = false → R.eq 6 17 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4026; let u2 := hm4103; hr4126 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4233 : R.eq 6 20 = false → R.eq 9 10 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4016; let u2 := hm4134; hr4136 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4249 : R.eq 5 6 = false → R.eq 5 10 = false → R.eq 8 10 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4032; let u2 := hm4092; hr4155 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 (R.symmF a0) (R.symmF u1)
  have c4258 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm3996; let u1 := hm4011; let u2 := hm4032; let u3 := hm4061; let u4 := hm4063; let u5 := hm4066; let u6 := hm4075; let u7 := hm4102; let u8 := hm4110; let u9 := hm4121; let u10 := hm4131; let u11 := hm4145; let u12 := R.transF1 a0 u4; let u13 := R.transF1 (R.symm 19 20 a1) u9; let u14 := R.symm 20 5 (r4_2 hr3993 (R.symmF u0) (R.symmF u13) (R.symmF u3) (R.symmF u12) (R.symmF u2)); let u15 := R.transF1 a0 u7; let u16 := R.transF1 (R.symm 19 20 a1) u1; let u17 := R.transF1 (R.symm 5 20 u14) u8; let u18 := R.transF1 (R.symm 5 20 u14) u6; let u19 := of_f (fun u_h => c4223 u_h u17 u18); let u20 := R.transF2 (R.symm 2 13 u19) u15; c4167 u20 u17 u16
  have c4259 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4007; let u1 := hm4024; let u2 := hm4042; let u3 := hm4045; let u4 := hm4056; let u5 := hm4061; let u6 := hm4092; let u7 := hm4102; let u8 := hm4103; let u9 := hm4105; let u10 := hm4114; let u11 := hm4121; let u12 := hm4132; let u13 := hm4134; let u14 := hm4145; let u15 := hm4151; let u16 := hm4163; let u17 := of_t (fun u_h => c4258 u_h a0); let u18 := R.transF1 (R.symm 19 20 a0) u11; let u19 := of_f (fun u_h => c4189 u_h u18 u17); let u20 := R.transF1 (R.symm 8 18 u19) u1; let u21 := R.transF1 (R.symm 8 18 u19) u6; let u22 := of_f (fun u_h => c4203 u_h u20 u21); let u23 := of_f (fun u_h => c4228 u20 u_h u21); let u24 := R.transF2 (R.symm 1 9 u22) u4; let u25 := R.transF2 (R.symm 1 9 u22) (R.symmF u2); let u26 := R.transF1 (R.symm 6 17 u23) u15; let u27 := of_f (fun u_h => c4184 u24 u_h u18); let u28 := R.transF1 (R.symm 1 20 u27) (R.symmF u10); let u29 := R.transF1 (R.symm 1 20 u27) (R.symmF u25); let u30 := R.transF2 (R.symm 1 20 u27) (R.symmF u14); let u31 := of_f (fun u_h => c4223 u_h u28 u29); let u32 := r4_1 hr3992 u7 (R.symmF u30) (R.symmF u8) (R.symmF u20) (R.symmF u0); let u33 := R.transF2 (R.symm 2 13 u31) u7; let u34 := R.transF2 u31 u3; let u35 := R.transF1 u32 u26; let u36 := of_f (fun u_h => c4199 u33 u28 u_h); let u37 := of_f (fun u_h => c4195 u35 u_h u34); R.transC u37 (R.symm 11 18 u36) u9
  have c4260 : R.eq 8 20 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 _ a2 => let u0 := hm4007; let u1 := hm4024; let u2 := hm4042; let u3 := hm4045; let u4 := hm4056; let u5 := hm4061; let u6 := hm4092; let u7 := hm4102; let u8 := hm4103; let u9 := hm4105; let u10 := hm4114; let u11 := hm4132; let u12 := hm4134; let u13 := hm4145; let u14 := hm4151; let u15 := hm4163; let u16 := of_f (fun u_h => c4189 u_h a0 a2); let u17 := R.transF1 (R.symm 8 18 u16) u1; let u18 := R.transF1 (R.symm 8 18 u16) u6; let u19 := of_f (fun u_h => c4203 u_h u17 u18); let u20 := of_f (fun u_h => c4228 u17 u_h u18); let u21 := R.transF1 (R.symm 6 17 u20) u14; let u22 := R.transF2 (R.symm 1 9 u19) u4; let u23 := R.transF2 (R.symm 1 9 u19) (R.symmF u2); let u24 := of_f (fun u_h => c4184 u22 u_h a0); let u25 := R.transF1 (R.symm 1 20 u24) (R.symmF u10); let u26 := R.transF1 (R.symm 1 20 u24) (R.symmF u23); let u27 := R.transF2 (R.symm 1 20 u24) (R.symmF u13); let u28 := r4_1 hr3992 u7 (R.symmF u27) (R.symmF u8) (R.symmF u17) (R.symmF u0); let u29 := R.transF1 u28 u21; let u30 := of_f (fun u_h => c4223 u_h u25 u26); let u31 := R.transF2 u30 u3; let u32 := of_f (fun u_h => c4195 u29 u_h u31); let u33 := R.transF1 (R.symm 0 18 u32) (R.symmF u9); let u34 := of_f (fun u_h => c4199 u_h u25 u33); R.transC (R.symm 2 13 u30) u34 u7
  have c4261 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4008; let u1 := hm4102; let u2 := hm4121; let u3 := hm4128; let u4 := hm4145; let u5 := of_f (fun u_h => c4260 u_h a0 a1); let u6 := R.transF2 (R.symm 8 20 u5) (R.symmF u0); let u7 := R.transF2 (R.symm 8 20 u5) (R.symmF u4); hr4081 u1 a0 (R.symmF u7) u3 (R.symmF u6) (R.symmF u2)
  have c4262 : R.eq 8 20 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3997; let u1 := hm4008; let u2 := hm4020; let u3 := hm4024; let u4 := hm4026; let u5 := hm4032; let u6 := hm4042; let u7 := hm4058; let u8 := hm4064; let u9 := hm4092; let u10 := hm4104; let u11 := hm4110; let u12 := hm4114; let u13 := hm4115; let u14 := hm4121; let u15 := hm4127; let u16 := hm4128; let u17 := hm4139; let u18 := R.transF1 (R.symm 8 20 a0) u3; let u19 := R.transF1 (R.symm 8 20 a0) u9; let u20 := R.transF2 (R.symm 8 20 a0) (R.symmF u0); let u21 := of_f (fun u_h => c4261 u_h a1); let u22 := R.symm 12 6 (r4_4 hr4025 (R.symmF u7) (R.symmF u18) (R.symmF u19) (R.symmF u15) u4); let u23 := R.transF1 (R.symm 13 19 u21) u10; let u24 := R.transF1 (R.symm 6 12 u22) u2; let u25 := R.transF1 u22 u17; let u26 := of_f (fun u_h => c4249 u25 u_h u20); let u27 := R.transF1 (R.symm 5 10 u26) u11; let u28 := R.transF2 (R.symm 8 20 a0) (R.symmF u1); let u29 := of_f (fun u_h => c4218 u25 u_h u28); let u30 := R.transF1 (R.symm 6 18 u29) u4; let u31 := of_f (fun u_h => c4192 u30 u_h u28); let u32 := R.transF1 (R.symm 1 19 u31) (R.symmF u12); let u33 := of_f (fun u_h => c4174 u_h u32 u23); let u34 := R.transF2 u33 u27; let u35 := of_f (fun u_h => c4233 u19 u34 u_h); let u36 := R.transF1 (R.symm 9 20 u35) u8; let u37 := of_f (fun u_h => c4224 u24 u36 u_h); R.transC u37 (R.symm 8 20 a0) u5
  have c4263 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4007; let u1 := hm4024; let u2 := hm4042; let u3 := hm4045; let u4 := hm4092; let u5 := hm4102; let u6 := hm4103; let u7 := hm4104; let u8 := hm4105; let u9 := hm4114; let u10 := hm4115; let u11 := hm4128; let u12 := hm4132; let u13 := hm4134; let u14 := hm4151; let u15 := hm4163; let u16 := of_t (fun u_h => c4259 u_h); let u17 := of_f (fun u_h => c4261 u_h a0); let u18 := R.transF1 (R.symm 13 19 u17) u7; let u19 := of_t (fun u_h => c4262 u_h a0); let u20 := R.transF1 u17 u10; let u21 := of_f (fun u_h => c4189 u_h u19 a0); let u22 := R.transF1 (R.symm 8 18 u21) u1; let u23 := R.transF1 (R.symm 8 18 u21) u4; let u24 := of_f (fun u_h => c4203 u_h u22 u23); let u25 := of_f (fun u_h => c4228 u22 u_h u23); let u26 := R.transF1 (R.symm 1 9 u24) (R.symmF u9); let u27 := of_f (fun u_h => c4174 u26 u_h u18); let u28 := R.transF2 (R.symm 1 9 u24) u20; let u29 := R.transF1 (R.symm 6 17 u25) u14; let u30 := R.transF2 (R.symm 2 19 u27) u16; let u31 := R.transF2 (R.symm 2 19 u27) (R.symmF u11); let u32 := R.trans 2 19 13 u27 (R.symm 13 19 u17); let u33 := r4_1 hr3992 u5 (R.symmF u28) (R.symmF u6) (R.symmF u22) (R.symmF u0); let u34 := of_f (fun u_h => c4199 u31 u30 u_h); let u35 := R.transF2 u32 u3; let u36 := R.transF1 u33 u29; let u37 := R.transF1 (R.symm 11 18 u34) u8; c4195 u36 u37 u35
  have c4272 : R.eq 5 20 = true → False := fun a0 => let u0 := hm4011; let u1 := hm4020; let u2 := hm4061; let u3 := hm4063; let u4 := hm4095; let u5 := hm4102; let u6 := hm4122; let u7 := hm4124; let u8 := hm4128; let u9 := hm4131; let u10 := hm4145; let u11 := of_t (fun u_h => c4259 u_h); let u12 := of_f (fun u_h => c4263 u_h); let u13 := R.transF1 (R.symm 14 18 u12) u2; let u14 := R.transF1 (R.symm 14 18 u12) u9; let u15 := R.transF2 (R.symm 5 20 a0) (R.symmF u11); let u16 := R.transF2 (R.symm 5 20 a0) (R.symmF u10); let u17 := r4_2 hr4002 u3 u15 u8 (R.symmF u14) (R.symmF u0); let u18 := R.transF1 (R.symm 5 7 u17) u4; let u19 := R.transF2 (R.symm 5 7 u17) (R.symmF u6); let u20 := of_f (fun u_h => c4218 u19 u_h u13); let u21 := R.transF2 u17 u16; let u22 := R.symm 13 6 (r4_1 hr4003 (R.symmF u7) (R.symmF u21) u1 u18 u6); R.transC (R.symm 6 13 u22) u20 u5
  exact let u0 := hm3996; let u1 := hm3997; let u2 := hm4020; let u3 := hm4024; let u4 := hm4026; let u5 := hm4032; let u6 := hm4042; let u7 := hm4058; let u8 := hm4061; let u9 := hm4063; let u10 := hm4064; let u11 := hm4092; let u12 := hm4102; let u13 := hm4104; let u14 := hm4110; let u15 := hm4114; let u16 := hm4115; let u17 := hm4121; let u18 := hm4127; let u19 := hm4128; let u20 := hm4139; let u21 := hm4145; let u22 := of_f (fun u_h => c4263 u_h); let u23 := R.transF1 (R.symm 14 18 u22) u8; let u24 := R.transF1 u22 u9; let u25 := of_t (fun u_h => c4272 u_h); let u26 := R.symm 20 8 (r4_1 hr3993 (R.symmF u0) (R.symmF u25) (R.symmF u8) (R.symmF u24) (R.symmF u5)); let u27 := R.transF1 (R.symm 8 20 u26) u3; let u28 := R.transF1 (R.symm 8 20 u26) u11; let u29 := R.transF2 (R.symm 8 20 u26) (R.symmF u1); let u30 := R.transF2 (R.symm 8 20 u26) (R.symmF u21); let u31 := R.symm 12 6 (r4_4 hr4025 (R.symmF u7) (R.symmF u27) (R.symmF u28) (R.symmF u18) u4); let u32 := r4_1 hr4081 u12 (R.symmF u30) u19 (R.symmF u23) (R.symmF u17); let u33 := R.transF1 (R.symm 6 12 u31) u2; let u34 := R.transF1 u31 u20; let u35 := R.transF1 (R.symm 13 19 u32) u13; let u36 := of_f (fun u_h => c4224 u33 u_h u25); let u37 := of_f (fun u_h => c4249 u34 u_h u29); let u38 := of_f (fun u_h => c4218 u34 u_h u23); let u39 := R.transF1 (R.symm 3 20 u36) (R.symmF u10); let u40 := R.transF1 (R.symm 5 10 u37) u14; let u41 := R.transF1 (R.symm 6 18 u38) u4; let u42 := of_f (fun u_h => c4233 u28 u_h u39); let u43 := of_f (fun u_h => c4192 u41 u_h u23); let u44 := R.transF1 u42 u40; let u45 := R.transF1 (R.symm 1 19 u43) (R.symmF u15); c4174 u44 u45 u35

theorem bad24_39 : ¬ PathGood 2 4 (codeToTourney 7 263204) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 263204 c
  have hm3999 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4071 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4148 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4014 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm4062 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4150 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4020 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm4027 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm4112 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4069 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm4121 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4146 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4115 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4089 : R.eq 3 10 = false := hm2_of hnomono 3 0 5 rfl
  have hm4106 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4002 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4013 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm3997 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4017 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm4010 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4116 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4164 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4047 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4128 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4135 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4070 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4016 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4072 : R.eq 16 18 = false := R.symmF (hm2_of hnomono 3 6 1 rfl)
  have hm4084 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm4185 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4157 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4179 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm4026 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4149 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm4035 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4066 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4083 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4136 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4050 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4064 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4052 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4117 : R.eq 0 11 = false := R.symmF (hm2_of hnomono 5 1 0 rfl)
  have hm4127 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4139 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hr4025 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 2 = false → R.eq 14 7 = false → R.eq 14 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 6 5 4 1 2 rfl
  have hr4058 : R.eq 10 14 = false → R.eq 10 9 = false → R.eq 10 18 = false → R.eq 14 9 = false → R.eq 14 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 0 5 4 3 6 rfl
  have hr4104 : R.eq 6 10 = false → R.eq 6 13 = false → R.eq 6 18 = false → R.eq 10 13 = false → R.eq 10 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 0 5 3 6 rfl
  have hr4107 : R.eq 2 5 = false → R.eq 2 18 = false → R.eq 2 19 = false → R.eq 5 18 = false → R.eq 5 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 1 2 3 6 4 rfl
  have hr4159 : R.eq 10 13 = false → R.eq 10 18 = false → R.eq 10 19 = false → R.eq 13 18 = false → R.eq 13 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 0 5 3 6 4 rfl
  have hr4122 : R.eq 2 5 = false → R.eq 2 3 = false → R.eq 2 10 = false → R.eq 5 3 = false → R.eq 5 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 1 2 3 0 5 rfl
  have hr4123 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 6 5 4 0 rfl
  have hr4131 : R.eq 10 11 = false → R.eq 10 2 = false → R.eq 10 5 = false → R.eq 11 2 = false → R.eq 11 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 0 5 1 2 3 rfl
  have hr4132 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 2 = false → R.eq 13 4 = false → R.eq 13 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 5 3 1 2 rfl
  have hr4140 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 4 3 1 0 rfl
  have hr4154 : R.eq 19 9 = false → R.eq 19 3 = false → R.eq 19 10 = false → R.eq 9 3 = false → R.eq 9 10 = false → R.eq 3 10 = false → False := hr4_of hnorain 6 4 3 0 5 rfl
  have hr4156 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 5 4 3 1 2 rfl
  have hr4163 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 5 = false → R.eq 7 2 = false → R.eq 7 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 6 4 1 2 3 rfl
  have hr4167 : R.eq 6 10 = false → R.eq 6 13 = false → R.eq 6 4 = false → R.eq 10 13 = false → R.eq 10 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 0 5 3 1 rfl
  have hr4170 : R.eq 5 18 = false → R.eq 5 20 = false → R.eq 5 14 = false → R.eq 18 20 = false → R.eq 18 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 2 3 6 5 4 rfl
  have hr4172 : R.eq 18 16 = false → R.eq 18 0 = false → R.eq 18 10 = false → R.eq 16 0 = false → R.eq 16 10 = false → R.eq 0 10 = false → False := hr4_of hnorain 3 6 1 0 5 rfl
  have hr4177 : R.eq 6 10 = false → R.eq 6 12 = false → R.eq 6 5 = false → R.eq 10 12 = false → R.eq 10 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 4 0 5 2 3 rfl
  have hr4186 : R.eq 8 1 = false → R.eq 8 10 = false → R.eq 8 13 = false → R.eq 1 10 = false → R.eq 1 13 = false → R.eq 10 13 = false → False := hr4_of hnorain 4 2 0 5 3 rfl
  have hr4087 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 8 = false → R.eq 18 19 = false → R.eq 18 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 3 6 4 2 rfl
  have hr3994 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr4000 : R.eq 18 20 = false → R.eq 18 11 = false → R.eq 18 0 = false → R.eq 20 11 = false → R.eq 20 0 = false → R.eq 11 0 = false → False := hr4_of hnorain 3 6 5 1 0 rfl
  have hr4015 : R.eq 13 18 = false → R.eq 13 16 = false → R.eq 13 2 = false → R.eq 18 16 = false → R.eq 18 2 = false → R.eq 16 2 = false → False := hr4_of hnorain 5 3 6 1 2 rfl
  have c4190 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4071; let u2 := hm4148; hr4025 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4209 : R.eq 9 10 = false → R.eq 10 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4062; let u2 := hm4150; hr4058 u0 (R.symmF a0) a1 (R.symmF u1) a2 u2
  have c4241 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 10 18 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4027; let u2 := hm4112; hr4104 u0 a0 a1 u1 a2 u2
  have c4243 : R.eq 2 18 = false → R.eq 2 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4069; let u1 := hm4121; let u2 := hm4146; hr4107 u1 a0 a1 u0 a2 u2
  have c4251 : R.eq 6 18 = false → R.eq 10 18 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4112; let u2 := hm4115; let u3 := hm4146; let u4 := r4_4 hr4159 u0 a1 a2 u1 u3; let u5 := R.transF1 u4 u2; c4241 u5 a0 a1
  have c4252 : R.eq 2 3 = false → R.eq 2 10 = false → R.eq 5 10 = false → False := fun a0 a1 a2 => let u0 := hm4089; let u1 := hm4106; let u2 := hm4121; hr4122 u2 a0 a1 (R.symmF u1) a2 u0
  have c4253 : R.eq 6 18 = false → R.eq 6 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4002; let u2 := hm4013; hr4123 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4259 : R.eq 2 10 = false → R.eq 5 10 = false → R.eq 5 11 = false → False := fun a0 a1 a2 => let u0 := hm3997; let u1 := hm4017; let u2 := hm4121; hr4131 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4260 : R.eq 2 13 = false → R.eq 2 20 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4116; let u2 := hm4164; hr4132 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4265 : R.eq 0 9 = false → R.eq 0 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4128; let u2 := hm4135; hr4140 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4274 : R.eq 3 19 = false → R.eq 9 10 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4070; let u1 := hm4089; let u2 := hm4128; hr4154 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u1
  have c4276 : R.eq 2 9 = false → R.eq 2 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4047; let u2 := hm4062; hr4156 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4278 : R.eq 10 18 = false → R.eq 10 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4027; let u1 := hm4112; let u2 := hm4146; hr4159 u0 a0 a1 u1 a2 u2
  have c4282 : R.eq 2 19 = false → R.eq 5 7 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4016; let u1 := hm4071; let u2 := hm4121; hr4163 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4285 : R.eq 4 6 = false → R.eq 6 13 = false → R.eq 4 10 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4027; let u2 := hm4116; hr4167 u0 a1 (R.symmF a0) u1 (R.symmF a2) (R.symmF u2)
  have c4288 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4013; let u2 := hm4069; hr4170 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c4290 : R.eq 0 18 = false → R.eq 10 16 = false → R.eq 10 18 = false → False := fun a0 a1 a2 => let u0 := hm4072; let u1 := hm4084; let u2 := hm4185; hr4172 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4295 : R.eq 5 6 = false → R.eq 6 12 = false → R.eq 5 10 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4157; let u2 := hm4179; hr4177 u0 a1 (R.symmF a0) u2 (R.symmF a2) (R.symmF u1)
  have c4302 : R.eq 1 13 = false → R.eq 8 10 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4026; let u1 := hm4027; let u2 := hm4149; hr4186 (R.symmF u0) a1 a2 u2 a0 u1
  have c4303 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4016; let u2 := hm4035; let u3 := hm4066; let u4 := hm4069; let u5 := hm4071; let u6 := hm4083; let u7 := hm4112; let u8 := hm4121; let u9 := hm4136; let u10 := hm4146; let u11 := hm4148; let u12 := hm4164; let u13 := R.transF1 a0 u4; let u14 := R.transF1 (R.symm 14 18 a0) u3; let u15 := R.transF1 a1 u12; let u16 := R.symm 13 8 (r4_2 hr4087 u7 u15 u10 (R.symmF u14) (R.symmF u9)); let u17 := R.transF2 (R.symm 8 13 u16) u12; let u18 := R.symm 20 5 (r4_2 hr3994 (R.symmF u0) (R.symmF u17) (R.symmF u3) (R.symmF u13) (R.symmF u2)); let u19 := R.transF1 (R.symm 5 20 u18) u8; let u20 := R.transF1 (R.symm 5 20 u18) u6; let u21 := of_f (fun u_h => c4260 u_h u19 u20); let u22 := R.transF2 (R.symm 2 13 u21) u7; let u23 := R.transF1 a0 u22; let u24 := R.transF1 (R.symm 19 20 a1) u1; c4190 u23 u19 u24
  have c4304 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4020; let u1 := hm4062; let u2 := hm4115; let u3 := hm4128; let u4 := hm4150; let u5 := hm4164; let u6 := of_t (fun u_h => c4303 u_h a0); let u7 := R.transF1 (R.symm 19 20 a0) u2; let u8 := of_f (fun u_h => c4253 u_h u7 u6); let u9 := R.transF1 (R.symm 6 18 u8) (R.symmF u0); let u10 := R.transF1 a0 u5; let u11 := R.transF1 (R.symm 19 20 a0) u3; let u12 := of_f (fun u_h => c4278 u9 u_h u10); let u13 := of_f (fun u_h => c4209 u_h u9 u6); let u14 := R.transF2 u13 u11; R.transC u12 a0 u14
  have c4305 : R.eq 5 20 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4083; let u1 := hm4112; let u2 := hm4121; let u3 := hm4146; let u4 := hm4164; let u5 := of_t (fun u_h => c4304 u_h); let u6 := R.transF2 (R.symm 5 20 a0) (R.symmF u5); let u7 := R.transF1 (R.symm 5 20 a0) u2; let u8 := R.transF1 (R.symm 5 20 a0) u0; let u9 := of_f (fun u_h => c4260 u_h u7 u8); let u10 := R.transF2 (R.symm 2 13 u9) a1; let u11 := R.transF2 (R.symm 2 13 u9) u1; c4243 u11 u10 u6
  have c4306 : R.eq 5 14 = true → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 _ a2 => let u0 := hm4002; let u1 := hm4014; let u2 := hm4020; let u3 := hm4050; let u4 := hm4064; let u5 := hm4070; let u6 := hm4083; let u7 := hm4084; let u8 := hm4106; let u9 := hm4121; let u10 := hm4128; let u11 := hm4146; let u12 := hm4148; let u13 := hm4179; let u14 := hm4185; let u15 := R.transF2 (R.symm 5 14 a0) (R.symmF u0); let u16 := R.transF2 (R.symm 5 14 a0) (R.symmF u1); let u17 := R.transF1 (R.symm 5 14 a0) u9; let u18 := R.transF1 (R.symm 5 14 a0) u6; let u19 := R.transF2 (R.symm 5 14 a0) (R.symmF u12); let u20 := of_f (fun u_h => c4295 u15 u_h u16); let u21 := of_f (fun u_h => c4276 u_h u17 u18); let u22 := R.transF2 (R.symm 6 12 u20) u4; let u23 := R.transF2 (R.symm 2 9 u21) u10; let u24 := R.transF2 (R.symm 2 9 u21) (R.symmF u5); let u25 := of_f (fun u_h => c4253 u_h u22 a2); let u26 := of_f (fun u_h => c4282 u23 u19 u_h); let u27 := of_f (fun u_h => c4252 u24 u_h u16); let u28 := R.transF2 u27 u3; let u29 := R.transF1 (R.symm 6 18 u25) (R.symmF u2); let u30 := of_f (fun u_h => c4290 u_h u28 u29); let u31 := R.transF2 (R.symm 0 18 u30) u11; let u32 := R.transF1 (R.symm 5 19 u26) u8; let u33 := R.transF1 (R.symm 5 19 u26) (R.symmF u16); let u34 := of_f (fun u_h => c4274 u32 u_h u33); let u35 := R.transF1 u34 u7; let u36 := of_f (fun u_h => c4265 u35 u31 u_h); R.transC u36 (R.symm 5 19 u26) u6
  have c4307 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := of_t (fun u_h => c4305 u_h a0); let u1 := of_t (fun u_h => c4306 u_h a0 a1); c4288 u1 u0 a1
  have c4308 : R.eq 13 19 = true → False := fun a0 => let u0 := hm4010; let u1 := hm4013; let u2 := hm4027; let u3 := hm4035; let u4 := hm4047; let u5 := hm4050; let u6 := hm4052; let u7 := hm4069; let u8 := hm4072; let u9 := hm4084; let u10 := hm4112; let u11 := hm4115; let u12 := hm4116; let u13 := hm4117; let u14 := hm4127; let u15 := hm4136; let u16 := hm4139; let u17 := hm4146; let u18 := hm4150; let u19 := hm4185; let u20 := of_t (fun u_h => c4304 u_h); let u21 := R.transF1 (R.symm 13 19 a0) u16; let u22 := R.transF1 a0 u11; let u23 := R.transF1 (R.symm 13 19 a0) u2; let u24 := R.transF1 a0 u15; let u25 := R.transF1 (R.symm 13 19 a0) u12; let u26 := of_f (fun u_h => c4274 u21 u_h u23); let u27 := R.transF1 u26 u9; let u28 := R.transF1 (R.symm 9 10 u26) u4; let u29 := R.transF2 u26 u18; let u30 := of_f (fun u_h => c4265 u27 u_h u25); let u31 := of_f (fun u_h => c4285 u_h u22 u28); let u32 := of_f (fun u_h => c4251 u_h u29 u23); let u33 := R.transF2 (R.symm 0 19 u30) u20; let u34 := R.transF2 (R.symm 0 19 u30) (R.symmF u17); let u35 := R.trans 0 19 13 u30 (R.symm 13 19 a0); let u36 := R.transF1 (R.symm 4 6 u31) u0; let u37 := R.transF1 (R.symm 6 18 u32) u36; let u38 := R.symm 18 11 (r4_1 hr4000 u1 (R.symmF u34) (R.symmF u6) (R.symmF u33) (R.symmF u13)); let u39 := of_f (fun u_h => c4290 u34 u_h u29); let u40 := R.transF2 u35 u19; let u41 := R.symm 13 2 (r4_2 hr4015 u10 u40 (R.symmF u8) (R.symmF u37) (R.symmF u5)); let u42 := R.transF1 u38 u7; let u43 := R.transF1 u39 u5; let u44 := R.transF1 (R.symm 2 13 u41) u14; let u45 := of_f (fun u_h => c4259 u43 u_h u42); let u46 := of_f (fun u_h => c4302 u44 u_h u24); R.transC u45 (R.symm 8 10 u46) u3
  exact let u0 := hm3999; let u1 := hm4035; let u2 := hm4066; let u3 := hm4069; let u4 := hm4112; let u5 := hm4136; let u6 := hm4146; let u7 := hm4164; let u8 := of_t (fun u_h => c4308 u_h); let u9 := of_t (fun u_h => c4305 u_h u8); let u10 := of_f (fun u_h => c4307 u8 u_h); let u11 := R.transF1 u10 u3; let u12 := R.transF1 (R.symm 14 18 u10) u2; let u13 := R.symm 20 8 (r4_1 hr3994 (R.symmF u0) (R.symmF u9) (R.symmF u2) (R.symmF u11) (R.symmF u1)); let u14 := R.symm 13 8 (r4_2 hr4087 u4 u8 u6 (R.symmF u12) (R.symmF u5)); R.transC (R.symm 8 13 u14) u13 u7

theorem bad24_40 : ¬ PathGood 2 4 (codeToTourney 7 262305) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 262305 c
  have hm3998 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm4021 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4048 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm4006 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4071 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4088 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm4019 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4090 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4129 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4007 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm3996 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4047 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4020 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4106 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4050 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm4067 : R.eq 7 9 = false := hm2_of hnomono 1 4 3 rfl
  have hm4115 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4043 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4111 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4010 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4072 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4107 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4085 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4089 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4112 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4000 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4001 : R.eq 0 7 = false := hm2_of hnomono 0 1 4 rfl
  have hm4061 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4075 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4105 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4135 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4013 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4039 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4049 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4074 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4125 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hr4008 : R.eq 7 8 = false → R.eq 7 5 = false → R.eq 7 18 = false → R.eq 8 5 = false → R.eq 8 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 1 4 2 3 6 rfl
  have hr4033 : R.eq 18 17 = false → R.eq 18 1 = false → R.eq 18 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 3 6 2 0 1 rfl
  have hr4037 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 7 = false → R.eq 13 4 = false → R.eq 13 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 6 5 3 1 4 rfl
  have hr4040 : R.eq 8 5 = false → R.eq 8 18 = false → R.eq 8 20 = false → R.eq 5 18 = false → R.eq 5 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 4 2 3 6 5 rfl
  have hr4055 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4056 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr4076 : R.eq 13 4 = false → R.eq 13 7 = false → R.eq 13 6 = false → R.eq 4 7 = false → R.eq 4 6 = false → R.eq 7 6 = false → False := hr4_of hnorain 5 3 1 4 0 rfl
  have hr4094 : R.eq 2 7 = false → R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 9 = false → R.eq 7 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 2 1 4 3 6 rfl
  have hr4110 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 0 = false → R.eq 12 1 = false → R.eq 12 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 6 5 2 0 1 rfl
  have hr4124 : R.eq 18 17 = false → R.eq 18 2 = false → R.eq 18 7 = false → R.eq 17 2 = false → R.eq 17 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 3 6 2 1 4 rfl
  have hr4134 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 5 3 0 1 rfl
  have hr4142 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 6 = false → R.eq 18 19 = false → R.eq 18 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 5 3 6 4 0 rfl
  have hr4005 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 7 = false → R.eq 12 2 = false → R.eq 12 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 6 5 2 1 4 rfl
  have hr4070 : R.eq 18 19 = false → R.eq 18 6 = false → R.eq 18 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 3 6 4 0 1 rfl
  have hr4036 : R.eq 5 18 = false → R.eq 5 19 = false → R.eq 5 6 = false → R.eq 18 19 = false → R.eq 18 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 2 3 6 4 0 rfl
  have c4144 : R.eq 5 7 = false → R.eq 7 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4021; let u2 := hm4048; hr4008 u0 (R.symmF a0) a1 (R.symmF u1) a2 u2
  have c4157 : R.eq 0 17 = false → R.eq 0 18 = false → R.eq 1 18 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4071; let u2 := hm4088; hr4033 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4158 : R.eq 4 20 = false → R.eq 7 13 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4090; let u2 := hm4129; hr4037 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4159 : R.eq 5 20 = false → R.eq 8 18 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4007; let u1 := hm4021; let u2 := hm4048; hr4040 (R.symmF u1) a1 a2 u2 a0 u0
  have c4166 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4007; let u2 := hm4047; hr4055 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4167 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3996; let u1 := hm4020; let u2 := hm4047; hr4056 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4178 : R.eq 4 6 = false → R.eq 6 13 = false → R.eq 7 13 = false → False := fun a0 a1 a2 => let u0 := hm4019; let u1 := hm4090; let u2 := hm4106; hr4076 (R.symmF u1) (R.symmF a2) (R.symmF a1) u0 a0 (R.symmF u2)
  have c4192 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4050; let u1 := hm4067; let u2 := hm4115; hr4094 u0 a0 a1 u1 a2 u2
  have c4204 : R.eq 0 12 = false → R.eq 0 20 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4043; let u1 := hm4071; let u2 := hm4111; hr4110 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4213 : R.eq 2 18 = false → R.eq 7 17 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4050; let u2 := hm4088; hr4124 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4221 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4072; let u1 := hm4107; let u2 := hm4129; hr4134 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4228 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4085; let u1 := hm4089; let u2 := hm4112; hr4142 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c4229 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4001; let u2 := hm4047; let u3 := hm4048; let u4 := hm4061; let u5 := hm4075; let u6 := hm4090; let u7 := hm4105; let u8 := hm4106; let u9 := hm4129; let u10 := hm4135; let u11 := R.transF1 (R.symm 14 18 a0) u0; let u12 := R.transF1 (R.symm 14 18 a0) u2; let u13 := R.transF1 (R.symm 19 20 a1) u7; let u14 := of_f (fun u_h => c4159 u_h u12 u13); let u15 := R.transF1 (R.symm 5 20 u14) u5; let u16 := R.transF1 a1 u9; let u17 := R.transF1 (R.symm 5 20 u14) u4; let u18 := of_f (fun u_h => c4228 u_h u11 u16); let u19 := R.transF1 (R.symm 6 13 u18) u10; let u20 := of_f (fun u_h => c4221 u19 u_h u15); let u21 := R.transF1 (R.symm 6 13 u18) (R.symmF u8); let u22 := R.transF1 (R.symm 0 20 u20) (R.symmF u1); c4158 u17 u21 u22
  have c4230 : R.eq 19 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4001; let u2 := hm4007; let u3 := hm4013; let u4 := hm4020; let u5 := hm4039; let u6 := hm4049; let u7 := hm4071; let u8 := hm4085; let u9 := hm4088; let u10 := hm4105; let u11 := hm4115; let u12 := of_t (fun u_h => c4229 u_h a0); let u13 := R.transF1 (R.symm 19 20 a0) u10; let u14 := of_f (fun u_h => c4166 u_h u13 u12); let u15 := R.transF1 (R.symm 8 18 u14) u3; let u16 := R.transF1 (R.symm 8 18 u14) u4; let u17 := R.transF1 (R.symm 8 18 u14) u0; let u18 := of_f (fun u_h => c4192 u_h u16 u17); let u19 := of_f (fun u_h => c4213 u16 u_h u17); let u20 := R.transF2 (R.symm 2 9 u18) u5; let u21 := R.transF2 (R.symm 2 9 u18) (R.symmF u6); let u22 := R.transF1 (R.symm 7 17 u19) u1; let u23 := of_f (fun u_h => c4167 u20 u_h u13); let u24 := of_f (fun u_h => c4157 u22 u_h u15); let u25 := R.transF1 (R.symm 2 20 u23) (R.symmF u21); let u26 := R.transF2 (R.symm 0 18 u24) u2; let u27 := R.transF2 (R.symm 0 18 u24) (R.symmF u8); c4221 u27 u26 u25
  have c4231 : R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm3998; let u1 := hm4001; let u2 := hm4007; let u3 := hm4013; let u4 := hm4020; let u5 := hm4039; let u6 := hm4049; let u7 := hm4071; let u8 := hm4085; let u9 := hm4088; let u10 := hm4115; let u11 := of_f (fun u_h => c4166 u_h a0 a1); let u12 := R.transF1 (R.symm 8 18 u11) u3; let u13 := R.transF1 (R.symm 8 18 u11) u4; let u14 := R.transF1 (R.symm 8 18 u11) u0; let u15 := of_f (fun u_h => c4192 u_h u13 u14); let u16 := of_f (fun u_h => c4213 u13 u_h u14); let u17 := R.transF2 (R.symm 2 9 u15) u5; let u18 := R.transF2 (R.symm 2 9 u15) (R.symmF u6); let u19 := R.transF1 (R.symm 7 17 u16) u1; let u20 := of_f (fun u_h => c4167 u17 u_h a0); let u21 := of_f (fun u_h => c4157 u19 u_h u12); let u22 := R.transF2 (R.symm 0 18 u21) u2; let u23 := R.transF1 (R.symm 2 20 u20) (R.symmF u18); let u24 := of_f (fun u_h => c4221 u_h u22 u23); R.transC (R.symm 0 13 u24) u21 u8
  have c4232 : R.eq 14 18 = false → False := fun a0 => let u0 := hm3998; let u1 := hm4001; let u2 := hm4007; let u3 := hm4013; let u4 := hm4020; let u5 := hm4021; let u6 := hm4043; let u7 := hm4048; let u8 := hm4050; let u9 := hm4074; let u10 := hm4089; let u11 := hm4106; let u12 := hm4111; let u13 := hm4112; let u14 := hm4125; let u15 := hm4135; let u16 := of_t (fun u_h => c4230 u_h); let u17 := of_f (fun u_h => c4231 u_h a0); let u18 := R.transF1 (R.symm 8 20 u17) u3; let u19 := R.transF1 (R.symm 8 20 u17) u4; let u20 := R.transF1 (R.symm 8 20 u17) u0; let u21 := R.symm 12 7 (r4_4 hr4005 (R.symmF u6) (R.symmF u19) (R.symmF u20) (R.symmF u9) u8); let u22 := R.transF1 (R.symm 7 12 u21) u1; let u23 := of_f (fun u_h => c4204 u22 u_h u18); let u24 := R.transF2 (R.symm 0 20 u23) (R.symmF u16); let u25 := R.transF2 (R.symm 0 20 u23) (R.symmF u2); let u26 := R.symm 18 6 (r4_1 hr4070 u13 (R.symmF u25) (R.symmF u10) (R.symmF u24) (R.symmF u15)); let u27 := R.transF2 (R.symm 8 20 u17) (R.symmF u2); let u28 := R.transF1 u21 u14; let u29 := R.transF1 (R.symm 6 18 u26) (R.symmF u11); c4144 u28 u29 u27
  have c4241 : R.eq 0 20 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4007; let u2 := hm4089; let u3 := hm4112; let u4 := hm4135; let u5 := of_t (fun u_h => c4230 u_h); let u6 := of_f (fun u_h => c4232 u_h); let u7 := R.transF1 (R.symm 14 18 u6) u0; let u8 := R.transF2 (R.symm 0 20 a0) (R.symmF u5); let u9 := R.transF2 (R.symm 0 20 a0) (R.symmF u1); hr4070 u3 (R.symmF u7) (R.symmF u9) (R.symmF u2) (R.symmF u8) (R.symmF u4)
  have c4242 : R.eq 8 20 = true → False := fun a0 => let u0 := hm3998; let u1 := hm4001; let u2 := hm4013; let u3 := hm4020; let u4 := hm4043; let u5 := hm4050; let u6 := hm4074; let u7 := hm4111; let u8 := of_t (fun u_h => c4241 u_h); let u9 := R.transF1 (R.symm 8 20 a0) u2; let u10 := R.transF1 (R.symm 8 20 a0) u3; let u11 := R.transF1 (R.symm 8 20 a0) u0; let u12 := of_f (fun u_h => c4204 u_h u8 u9); let u13 := R.symm 12 7 (r4_4 hr4005 (R.symmF u4) (R.symmF u10) (R.symmF u11) (R.symmF u6) u5); R.transC u12 (R.symm 7 12 u13) u1
  exact let u0 := hm4000; let u1 := hm4001; let u2 := hm4047; let u3 := hm4048; let u4 := hm4061; let u5 := hm4075; let u6 := hm4089; let u7 := hm4090; let u8 := hm4106; let u9 := hm4112; let u10 := hm4129; let u11 := of_t (fun u_h => c4230 u_h); let u12 := of_f (fun u_h => c4232 u_h); let u13 := R.transF1 (R.symm 14 18 u12) u0; let u14 := R.transF1 (R.symm 14 18 u12) u2; let u15 := of_t (fun u_h => c4241 u_h); let u16 := of_t (fun u_h => c4242 u_h); let u17 := of_f (fun u_h => c4159 u_h u14 u16); let u18 := R.transF2 (R.symm 5 20 u17) (R.symmF u11); let u19 := R.transF1 (R.symm 5 20 u17) u5; let u20 := R.transF2 (R.symm 5 20 u17) (R.symmF u10); let u21 := r4_2 hr4036 u3 u18 u9 (R.symmF u13) (R.symmF u6); let u22 := of_f (fun u_h => c4221 u_h u15 u19); let u23 := R.transF1 (R.symm 5 6 u21) u4; let u24 := R.transF2 u21 u20; let u25 := R.transF1 (R.symm 0 13 u22) (R.symmF u1); c4178 u23 u24 u25

theorem bad24_41 : ¬ PathGood 2 4 (codeToTourney 7 263328) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 263328 c
  have hm4014 : R.eq 10 14 = false := hm2_of hnomono 0 5 4 rfl
  have hm4041 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4075 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4078 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm3999 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4013 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4039 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4051 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4067 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4030 : R.eq 10 13 = false := hm2_of hnomono 0 5 3 rfl
  have hm4037 : R.eq 4 7 = false := hm2_of hnomono 3 1 4 rfl
  have hm4137 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4012 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4015 : R.eq 10 11 = false := hm2_of hnomono 0 5 1 rfl
  have hm4167 : R.eq 1 10 = false := hm2_of hnomono 2 0 5 rfl
  have hm4020 : R.eq 6 10 = false := hm2_of hnomono 4 0 5 rfl
  have hm4133 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4136 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4165 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4080 : R.eq 2 7 = false := hm2_of hnomono 2 1 4 rfl
  have hm4109 : R.eq 7 9 = false := hm2_of hnomono 1 4 3 rfl
  have hm4168 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4135 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm4021 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4098 : R.eq 0 10 = false := hm2_of hnomono 1 0 5 rfl
  have hm4205 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4177 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4200 : R.eq 10 12 = false := hm2_of hnomono 0 5 2 rfl
  have hm4005 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4070 : R.eq 7 16 = false := R.symmF (hm2_of hnomono 6 1 4 rfl)
  have hm4082 : R.eq 16 18 = false := R.symmF (hm2_of hnomono 3 6 1 rfl)
  have hm4097 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4149 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4156 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4157 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4158 : R.eq 6 7 = false := R.symmF (hm2_of hnomono 1 4 0 rfl)
  have hm4003 : R.eq 7 8 = false := hm2_of hnomono 1 4 2 rfl
  have hm4029 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4056 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4169 : R.eq 7 11 = false := R.symmF (hm2_of hnomono 5 1 4 rfl)
  have hm4071 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4120 : R.eq 2 12 = false := R.symmF (hm2_of hnomono 5 2 1 rfl)
  have hm4184 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hr4018 : R.eq 10 14 = false → R.eq 10 8 = false → R.eq 10 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 0 5 4 2 3 rfl
  have hr4044 : R.eq 14 8 = false → R.eq 14 5 = false → R.eq 14 18 = false → R.eq 8 5 = false → R.eq 8 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 5 4 2 3 6 rfl
  have hr4087 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr3995 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr4088 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 2 = false → R.eq 14 8 = false → R.eq 14 2 = false → R.eq 8 2 = false → False := hr4_of hnorain 6 5 4 2 1 rfl
  have hr4089 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4091 : R.eq 10 13 = false → R.eq 10 4 = false → R.eq 10 7 = false → R.eq 13 4 = false → R.eq 13 7 = false → R.eq 4 7 = false → False := hr4_of hnorain 0 5 3 1 4 rfl
  have hr4107 : R.eq 17 1 = false → R.eq 17 10 = false → R.eq 17 11 = false → R.eq 1 10 = false → R.eq 1 11 = false → R.eq 10 11 = false → False := hr4_of hnorain 6 2 0 5 1 rfl
  have hr4118 : R.eq 6 10 = false → R.eq 6 13 = false → R.eq 6 18 = false → R.eq 10 13 = false → R.eq 10 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 0 5 3 6 rfl
  have hr4179 : R.eq 10 13 = false → R.eq 10 18 = false → R.eq 10 19 = false → R.eq 13 18 = false → R.eq 13 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 0 5 3 6 4 rfl
  have hr4142 : R.eq 2 7 = false → R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 9 = false → R.eq 7 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 2 1 4 3 6 rfl
  have hr4171 : R.eq 9 18 = false → R.eq 9 17 = false → R.eq 9 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 4 3 6 2 0 rfl
  have hr4176 : R.eq 18 17 = false → R.eq 18 2 = false → R.eq 18 7 = false → R.eq 17 2 = false → R.eq 17 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 3 6 2 1 4 rfl
  have hr4182 : R.eq 16 0 = false → R.eq 16 10 = false → R.eq 16 14 = false → R.eq 0 10 = false → R.eq 0 14 = false → R.eq 10 14 = false → False := hr4_of hnorain 6 1 0 5 4 rfl
  have hr4199 : R.eq 6 10 = false → R.eq 6 12 = false → R.eq 6 5 = false → R.eq 10 12 = false → R.eq 10 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 4 0 5 2 3 rfl
  have hr3992 : R.eq 14 9 = false → R.eq 14 18 = false → R.eq 14 17 = false → R.eq 9 18 = false → R.eq 9 17 = false → R.eq 18 17 = false → False := hr4_of hnorain 5 4 3 6 2 rfl
  have hr4011 : R.eq 20 12 = false → R.eq 20 2 = false → R.eq 20 7 = false → R.eq 12 2 = false → R.eq 12 7 = false → R.eq 2 7 = false → False := hr4_of hnorain 6 5 2 1 4 rfl
  have hr4104 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 8 = false → R.eq 18 19 = false → R.eq 18 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 3 6 4 2 rfl
  have c4209 : R.eq 5 10 = false → R.eq 8 10 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4041; let u2 := hm4075; hr4018 u0 (R.symmF a1) (R.symmF a0) (R.symmF u2) (R.symmF a2) (R.symmF u1)
  have c4218 : R.eq 5 14 = false → R.eq 8 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4041; let u1 := hm4075; let u2 := hm4078; hr4044 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4234 : R.eq 5 20 = false → R.eq 8 18 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4013; let u2 := hm4041; let u3 := hm4075; let u4 := hm4078; let u5 := R.symm 18 14 (r4_1 hr4087 u1 (R.symmF a1) (R.symmF u0) (R.symmF a2) (R.symmF u3)); let u6 := R.transF1 u5 u4; hr3995 (R.symmF u0) (R.symmF a2) (R.symmF a0) (R.symmF u3) (R.symmF u6) (R.symmF u2)
  have c4243 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4013; let u2 := hm4075; hr4087 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4244 : R.eq 2 14 = false → R.eq 2 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4039; let u2 := hm4075; hr4088 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4245 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4051; let u2 := hm4067; hr4089 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4247 : R.eq 4 10 = false → R.eq 7 10 = false → R.eq 7 13 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4037; let u2 := hm4137; hr4091 u0 (R.symmF a0) (R.symmF a1) (R.symmF u2) (R.symmF a2) u1
  have c4258 : R.eq 1 11 = false → R.eq 10 17 = false → R.eq 11 17 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4015; let u2 := hm4167; hr4107 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4267 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 10 18 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4030; let u2 := hm4133; hr4118 u0 a0 a1 u1 a2 u2
  have c4282 : R.eq 6 18 = false → R.eq 10 18 = false → R.eq 10 19 = false → False := fun a0 a1 a2 => let u0 := hm4030; let u1 := hm4133; let u2 := hm4136; let u3 := hm4165; let u4 := of_f (fun u_h => c4267 u_h a0 a1); let u5 := R.transF2 u4 u2; hr4179 u0 a1 a2 u1 u5 u3
  have c4284 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4080; let u1 := hm4109; let u2 := hm4168; hr4142 u0 a0 a1 u1 a2 u2
  have c4303 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 9 17 = false → False := fun a0 a1 a2 => let u0 := hm4012; let u1 := hm4135; let u2 := hm4168; hr4171 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4308 : R.eq 2 18 = false → R.eq 7 17 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4080; let u2 := hm4135; hr4176 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4313 : R.eq 0 14 = false → R.eq 10 16 = false → R.eq 14 16 = false → False := fun a0 a1 a2 => let u0 := hm4014; let u1 := hm4098; let u2 := hm4205; hr4182 (R.symmF u2) (R.symmF a1) (R.symmF a2) u1 a0 u0
  have c4329 : R.eq 5 6 = false → R.eq 6 12 = false → R.eq 5 10 = false → False := fun a0 a1 a2 => let u0 := hm4020; let u1 := hm4177; let u2 := hm4200; hr4199 u0 a1 (R.symmF a0) u2 (R.symmF a2) (R.symmF u1)
  have c4335 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4005; let u1 := hm4014; let u2 := hm4041; let u3 := hm4070; let u4 := hm4075; let u5 := hm4078; let u6 := hm4082; let u7 := hm4097; let u8 := hm4133; let u9 := hm4137; let u10 := hm4149; let u11 := hm4156; let u12 := hm4157; let u13 := hm4158; let u14 := hm4165; let u15 := hm4205; let u16 := R.transF1 (R.symm 14 18 a0) u0; let u17 := R.transF1 (R.symm 14 18 a0) u1; let u18 := R.transF1 (R.symm 14 18 a0) u4; let u19 := R.transF1 a0 u5; let u20 := R.transF1 (R.symm 19 20 a1) u12; let u21 := of_f (fun u_h => c4282 u16 u17 u_h); let u22 := of_f (fun u_h => c4267 u_h u16 u17); let u23 := of_f (fun u_h => c4234 u_h u18 u20); let u24 := R.transF1 u21 u12; let u25 := of_f (fun u_h => c4209 u_h u24 u19); let u26 := R.transF2 (R.symm 14 18 a0) (R.symmF u6); let u27 := R.transF1 (R.symm 19 20 a1) u10; let u28 := R.transF1 (R.symm 6 13 u22) (R.symmF u13); let u29 := R.transF1 (R.symm 5 20 u23) u7; let u30 := R.transF1 (R.symm 5 10 u25) u7; let u31 := of_f (fun u_h => c4245 u_h u29 u27); let u32 := of_f (fun u_h => c4247 u30 u_h u28); let u33 := R.transF1 (R.symm 4 14 u31) u11; let u34 := R.transF2 u32 u3; c4313 u33 u34 u26
  have c4336 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4003; let u1 := hm4014; let u2 := hm4021; let u3 := hm4029; let u4 := hm4039; let u5 := hm4056; let u6 := hm4067; let u7 := hm4135; let u8 := hm4157; let u9 := hm4167; let u10 := hm4168; let u11 := hm4169; let u12 := of_t (fun u_h => c4335 u_h a0); let u13 := R.transF1 (R.symm 19 20 a0) u8; let u14 := of_f (fun u_h => c4243 u_h u13 u12); let u15 := R.transF1 (R.symm 8 18 u14) u3; let u16 := R.transF1 (R.symm 8 18 u14) u4; let u17 := R.transF1 (R.symm 8 18 u14) u0; let u18 := of_f (fun u_h => c4284 u_h u16 u17); let u19 := of_f (fun u_h => c4308 u16 u_h u17); let u20 := R.transF2 (R.symm 2 9 u18) u6; let u21 := R.transF2 u18 u2; let u22 := R.transF1 (R.symm 7 17 u19) (R.symmF u11); let u23 := of_f (fun u_h => c4244 u20 u_h u13); let u24 := r4_2 hr3992 (R.symmF u6) u12 u10 u21 (R.symmF u7); let u25 := of_f (fun u_h => c4303 u_h u15 u21); let u26 := R.transF2 (R.symm 2 20 u23) (R.symmF u5); let u27 := R.transF1 (R.symm 14 17 u24) u1; let u28 := R.trans 1 9 2 u25 (R.symm 2 9 u18); let u29 := of_f (fun u_h => c4258 u_h u27 u22); R.transC (R.symm 1 2 u28) u29 u26
  have c4337 : R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4003; let u1 := hm4014; let u2 := hm4021; let u3 := hm4029; let u4 := hm4039; let u5 := hm4056; let u6 := hm4067; let u7 := hm4135; let u8 := hm4167; let u9 := hm4168; let u10 := hm4169; let u11 := of_f (fun u_h => c4243 u_h a0 a1); let u12 := R.transF1 (R.symm 8 18 u11) u3; let u13 := R.transF1 (R.symm 8 18 u11) u4; let u14 := R.transF1 (R.symm 8 18 u11) u0; let u15 := of_f (fun u_h => c4284 u_h u13 u14); let u16 := of_f (fun u_h => c4308 u13 u_h u14); let u17 := R.transF2 (R.symm 2 9 u15) u6; let u18 := R.transF2 u15 u2; let u19 := R.transF1 (R.symm 7 17 u16) (R.symmF u10); let u20 := of_f (fun u_h => c4244 u17 u_h a0); let u21 := r4_2 hr3992 (R.symmF u6) a1 u9 u18 (R.symmF u7); let u22 := of_f (fun u_h => c4303 u_h u12 u18); let u23 := R.transF2 (R.symm 2 20 u20) (R.symmF u5); let u24 := R.transF1 (R.symm 14 17 u21) u1; let u25 := R.trans 1 9 2 u22 (R.symm 2 9 u15); let u26 := of_f (fun u_h => c4258 u_h u24 u19); R.transC (R.symm 1 2 u25) u26 u23
  have c4338 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4003; let u1 := hm4005; let u2 := hm4013; let u3 := hm4014; let u4 := hm4039; let u5 := hm4071; let u6 := hm4075; let u7 := hm4078; let u8 := hm4080; let u9 := hm4120; let u10 := hm4158; let u11 := hm4200; let u12 := of_f (fun u_h => c4337 u_h a0); let u13 := R.transF2 (R.symm 8 20 u12) (R.symmF u2); let u14 := R.transF1 (R.symm 8 20 u12) u4; let u15 := R.transF1 (R.symm 8 20 u12) u0; let u16 := of_f (fun u_h => c4218 u_h u13 a0); let u17 := R.symm 12 7 (r4_4 hr4011 (R.symmF u5) (R.symmF u14) (R.symmF u15) (R.symmF u9) u8); let u18 := R.transF2 (R.symm 5 14 u16) (R.symmF u1); let u19 := R.transF2 (R.symm 5 14 u16) (R.symmF u3); let u20 := R.transF1 (R.symm 7 12 u17) u10; c4329 u18 u20 u19
  exact let u0 := hm4005; let u1 := hm4014; let u2 := hm4041; let u3 := hm4075; let u4 := hm4078; let u5 := hm4133; let u6 := hm4136; let u7 := hm4157; let u8 := hm4165; let u9 := hm4184; let u10 := of_t (fun u_h => c4336 u_h); let u11 := of_f (fun u_h => c4338 u_h); let u12 := R.transF1 (R.symm 14 18 u11) u0; let u13 := R.transF1 (R.symm 14 18 u11) u1; let u14 := R.transF1 (R.symm 14 18 u11) u3; let u15 := R.transF1 u11 u4; let u16 := of_f (fun u_h => c4267 u_h u12 u13); let u17 := of_f (fun u_h => c4282 u12 u13 u_h); let u18 := R.transF2 u16 u6; let u19 := R.transF2 (R.symm 10 19 u17) u10; let u20 := R.transF1 u17 u7; let u21 := R.symm 13 8 (r4_2 hr4104 u5 u18 u8 (R.symmF u14) (R.symmF u7)); let u22 := of_f (fun u_h => c4209 u_h u20 u15); let u23 := R.transF2 (R.symm 8 13 u21) u9; let u24 := R.transF2 (R.symm 5 10 u22) u19; c4234 u24 u14 u23

theorem bad24_42 : ¬ PathGood 2 4 (codeToTourney 7 264225) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 264225 c
  have hm4036 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4061 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4063 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm4011 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4092 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4105 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm4093 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4096 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4015 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4132 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4141 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4001 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4012 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4137 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4086 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4145 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4054 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4116 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4139 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4064 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm3999 : R.eq 2 11 = false := hm2_of hnomono 2 1 5 rfl
  have hm4020 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4103 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4134 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4122 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4005 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4106 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4108 : R.eq 0 11 = false := hm2_of hnomono 0 1 5 rfl
  have hm4124 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4149 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4158 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4119 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4021 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4044 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4091 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4107 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4133 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4025 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4034 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hr4040 : R.eq 14 8 = false → R.eq 14 5 = false → R.eq 14 18 = false → R.eq 8 5 = false → R.eq 8 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 5 4 2 3 6 rfl
  have hr4046 : R.eq 18 17 = false → R.eq 18 1 = false → R.eq 18 0 = false → R.eq 17 1 = false → R.eq 17 0 = false → R.eq 1 0 = false → False := hr4_of hnorain 3 6 2 0 1 rfl
  have hr4075 : R.eq 8 5 = false → R.eq 8 3 = false → R.eq 8 0 = false → R.eq 5 3 = false → R.eq 5 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 4 2 3 0 1 rfl
  have hr4113 : R.eq 19 7 = false → R.eq 19 11 = false → R.eq 19 13 = false → R.eq 7 11 = false → R.eq 7 13 = false → R.eq 11 13 = false → False := hr4_of hnorain 6 4 1 5 3 rfl
  have hr4120 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 6 5 4 1 rfl
  have hr4125 : R.eq 11 12 = false → R.eq 11 5 = false → R.eq 11 18 = false → R.eq 12 5 = false → R.eq 12 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 1 5 2 3 6 rfl
  have hr4136 : R.eq 11 14 = false → R.eq 11 9 = false → R.eq 11 18 = false → R.eq 14 9 = false → R.eq 14 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 1 5 4 3 6 rfl
  have hr4138 : R.eq 11 14 = false → R.eq 11 8 = false → R.eq 11 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 1 5 4 2 3 rfl
  have hr4154 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 0 = false → R.eq 9 3 = false → R.eq 9 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 4 3 0 1 rfl
  have hr4156 : R.eq 18 17 = false → R.eq 18 2 = false → R.eq 18 11 = false → R.eq 17 2 = false → R.eq 17 11 = false → R.eq 2 11 = false → False := hr4_of hnorain 3 6 2 1 5 rfl
  have hr4159 : R.eq 5 18 = false → R.eq 5 20 = false → R.eq 5 14 = false → R.eq 18 20 = false → R.eq 18 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 2 3 6 5 4 rfl
  have hr4037 : R.eq 7 11 = false → R.eq 7 13 = false → R.eq 7 18 = false → R.eq 11 13 = false → R.eq 11 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 1 5 3 6 rfl
  have hr3996 : R.eq 11 13 = false → R.eq 11 18 = false → R.eq 11 19 = false → R.eq 13 18 = false → R.eq 13 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 1 5 3 6 4 rfl
  have hr4163 : R.eq 19 8 = false → R.eq 19 5 = false → R.eq 19 3 = false → R.eq 8 5 = false → R.eq 8 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 6 4 2 3 0 rfl
  have hr4083 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 8 = false → R.eq 18 19 = false → R.eq 18 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 3 6 4 2 rfl
  have hr4090 : R.eq 18 19 = false → R.eq 18 6 = false → R.eq 18 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 3 6 4 0 1 rfl
  have hr4009 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 11 = false → R.eq 9 4 = false → R.eq 9 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 6 4 3 1 5 rfl
  have hr4017 : R.eq 8 1 = false → R.eq 8 0 = false → R.eq 8 11 = false → R.eq 1 0 = false → R.eq 1 11 = false → R.eq 0 11 = false → False := hr4_of hnorain 4 2 0 1 5 rfl
  have hr3998 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have c4173 : R.eq 5 14 = false → R.eq 8 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4061; let u2 := hm4063; hr4040 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4177 : R.eq 0 17 = false → R.eq 0 18 = false → R.eq 1 18 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4092; let u2 := hm4105; hr4046 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4193 : R.eq 0 5 = false → R.eq 0 8 = false → R.eq 3 8 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4093; let u2 := hm4096; hr4075 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4212 : R.eq 7 13 = false → R.eq 11 19 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4132; let u2 := hm4141; hr4113 (R.symmF u0) (R.symmF a1) (R.symmF a2) u2 a0 u1
  have c4217 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4012; let u2 := hm4137; hr4120 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4220 : R.eq 5 11 = false → R.eq 11 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4063; let u1 := hm4086; let u2 := hm4145; hr4125 u1 (R.symmF a0) a1 (R.symmF u2) a2 u0
  have c4228 : R.eq 9 11 = false → R.eq 11 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4054; let u1 := hm4116; let u2 := hm4139; hr4136 u1 (R.symmF a0) a1 (R.symmF u0) a2 u2
  have c4229 : R.eq 5 11 = false → R.eq 8 11 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4061; let u2 := hm4116; hr4138 u2 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c4240 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 3 14 = false → False := fun a0 a1 a2 => let u0 := hm4054; let u1 := hm4064; let u2 := hm4093; hr4154 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4242 : R.eq 2 18 = false → R.eq 11 17 = false → R.eq 11 18 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4020; let u2 := hm4105; hr4156 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4244 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4012; let u2 := hm4063; hr4159 u2 a1 a0 u1 (R.symmF a2) (R.symmF u0)
  have c4246 : R.eq 7 18 = false → R.eq 11 18 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4015; let u1 := hm4103; let u2 := hm4132; let u3 := hm4134; let u4 := hm4141; let u5 := r4_1 hr4037 u4 a0 u2 a1 u1; let u6 := R.transF2 u5 u0; hr3996 u2 a1 a2 u1 u6 u3
  have c4248 : R.eq 3 8 = false → R.eq 3 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4096; let u2 := hm4122; hr4163 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4250 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4005; let u1 := hm4061; let u2 := hm4063; let u3 := hm4093; let u4 := hm4096; let u5 := hm4103; let u6 := hm4106; let u7 := hm4108; let u8 := hm4116; let u9 := hm4122; let u10 := hm4124; let u11 := hm4134; let u12 := hm4137; let u13 := hm4149; let u14 := hm4158; let u15 := R.transF1 (R.symm 14 18 a0) u12; let u16 := R.transF1 (R.symm 14 18 a0) u8; let u17 := R.transF1 a0 u2; let u18 := R.transF1 (R.symm 14 18 a0) u1; let u19 := R.transF1 a1 u13; let u20 := of_f (fun u_h => c4246 u15 u16 u_h); let u21 := R.symm 13 8 (r4_2 hr4083 u5 u19 u11 (R.symmF u18) (R.symmF u9)); let u22 := R.transF1 u20 u9; let u23 := of_f (fun u_h => c4229 u_h u22 u17); let u24 := R.transF1 (R.symm 14 18 a0) u0; let u25 := R.transF1 (R.symm 11 19 u20) u7; let u26 := R.transF1 u21 u10; let u27 := R.transF1 u23 u7; let u28 := R.symm 18 0 (r4_2 hr4090 u11 (R.symmF u24) (R.symmF u6) (R.symmF u25) (R.symmF u14)); let u29 := of_f (fun u_h => c4193 u27 u_h u26); R.transC (R.symm 0 8 u29) u28 u18
  have c4251 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4015; let u1 := hm4103; let u2 := hm4119; let u3 := hm4132; let u4 := hm4134; let u5 := hm4137; let u6 := hm4139; let u7 := hm4141; let u8 := hm4149; let u9 := of_t (fun u_h => c4250 u_h a0); let u10 := R.transF1 a0 u8; let u11 := R.transF1 (R.symm 19 20 a0) u0; let u12 := of_f (fun u_h => c4217 u_h u11 u9); let u13 := R.transF2 (R.symm 7 18 u12) (R.symmF u1); let u14 := of_f (fun u_h => c4212 u13 u_h u10); let u15 := R.transF2 (R.symm 11 19 u14) (R.symmF u4); let u16 := R.transF1 u14 u2; c4228 u16 u15 u9
  have c4252 : R.eq 11 19 = true → R.eq 5 20 = true → False := fun a0 a1 => let u0 := hm4001; let u1 := hm4122; let u2 := of_t (fun u_h => c4251 u_h); let u3 := R.transF2 (R.symm 5 20 a1) (R.symmF u2); let u4 := R.transF2 (R.symm 5 20 a1) (R.symmF u0); let u5 := R.transF1 a0 u3; let u6 := R.transF1 a0 u1; c4229 u5 u6 u4
  have c4253 : R.eq 11 19 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4103; let u1 := hm4132; let u2 := hm4137; let u3 := hm4141; let u4 := hm4149; let u5 := of_f (fun u_h => c4212 u_h a0 a1); let u6 := R.transF2 (R.symm 7 13 u5) u4; let u7 := R.transF2 (R.symm 7 13 u5) u0; c4217 u7 u6 a2
  have c4254 : R.eq 11 19 = true → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4119; let u1 := hm4134; let u2 := hm4139; let u3 := R.transF2 (R.symm 11 19 a0) (R.symmF u1); let u4 := R.transF1 a0 u0; c4228 u4 u3 a1
  have c4255 : R.eq 5 20 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4021; let u1 := hm4044; let u2 := hm4091; let u3 := hm4092; let u4 := hm4096; let u5 := hm4105; let u6 := hm4107; let u7 := hm4108; let u8 := hm4116; let u9 := hm4119; let u10 := hm4133; let u11 := hm4139; let u12 := hm4145; let u13 := of_t (fun u_h => c4254 u_h a1); let u14 := of_f (fun u_h => c4253 u13 u_h a1); let u15 := R.transF1 (R.symm 13 19 u14) u6; let u16 := r4_4 hr4009 (R.symmF u9) (R.symmF u15) (R.symmF u13) (R.symmF u1) u2; let u17 := R.transF2 u16 u11; let u18 := of_f (fun u_h => c4244 u_h a0 a1); let u19 := R.transF1 u16 u7; let u20 := R.transF1 (R.symm 5 14 u18) u4; let u21 := R.transF2 u18 u0; let u22 := R.transF2 (R.symm 5 14 u18) (R.symmF u8); let u23 := of_f (fun u_h => c4240 u19 u_h u20); let u24 := R.transF2 (R.symm 0 14 u23) u21; let u25 := of_f (fun u_h => c4220 u22 u17 u_h); let u26 := R.transF2 (R.symm 0 14 u23) a1; let u27 := R.transF1 (R.symm 12 18 u25) u10; c4177 u24 u26 u27
  have c4256 : R.eq 11 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4001; let u1 := hm4011; let u2 := hm4025; let u3 := hm4034; let u4 := hm4044; let u5 := hm4061; let u6 := hm4063; let u7 := hm4064; let u8 := hm4091; let u9 := hm4092; let u10 := hm4093; let u11 := hm4107; let u12 := hm4108; let u13 := hm4119; let u14 := hm4124; let u15 := hm4139; let u16 := of_t (fun u_h => c4251 u_h); let u17 := of_f (fun u_h => c4253 a0 u_h a1); let u18 := of_f (fun u_h => c4255 u_h a1); let u19 := R.transF1 (R.symm 13 19 u17) u14; let u20 := R.transF1 (R.symm 13 19 u17) u11; let u21 := R.transF2 (R.symm 5 20 u18) (R.symmF u16); let u22 := R.transF2 (R.symm 5 20 u18) (R.symmF u0); let u23 := of_f (fun u_h => c4248 u_h u19 u21); let u24 := r4_4 hr4009 (R.symmF u13) (R.symmF u20) (R.symmF a0) (R.symmF u4) u8; let u25 := of_f (fun u_h => c4173 u22 u_h a1); let u26 := R.transF1 (R.symm 3 8 u23) u10; let u27 := R.transF2 u23 u7; let u28 := R.transF2 u24 u15; let u29 := R.transF1 (R.symm 9 11 u24) u27; let u30 := R.transF1 (R.symm 8 18 u25) u3; let u31 := r4_4 hr4017 (R.symmF u2) (R.symmF u26) u29 (R.symmF u9) u12; let u32 := of_f (fun u_h => c4242 u30 u_h u28); R.transC u31 u32 u1
  have c4257 : R.eq 14 18 = false → False := fun a0 => let u0 := of_t (fun u_h => c4254 u_h a0); c4256 u0 a0
  exact let u0 := hm4001; let u1 := hm4015; let u2 := hm4036; let u3 := hm4061; let u4 := hm4063; let u5 := hm4103; let u6 := hm4116; let u7 := hm4122; let u8 := hm4132; let u9 := hm4134; let u10 := hm4137; let u11 := hm4141; let u12 := hm4149; let u13 := of_f (fun u_h => c4257 u_h); let u14 := R.transF1 (R.symm 14 18 u13) u10; let u15 := R.transF1 (R.symm 14 18 u13) u6; let u16 := R.transF1 u13 u4; let u17 := R.transF1 (R.symm 14 18 u13) u3; let u18 := r4_1 hr4037 u11 u14 u8 u15 u5; let u19 := of_f (fun u_h => c4246 u14 u15 u_h); let u20 := R.transF2 u18 u1; let u21 := of_t (fun u_h => c4252 u19 u_h); let u22 := R.symm 13 8 (r4_2 hr4083 u5 u20 u9 (R.symmF u17) (R.symmF u7)); let u23 := R.symm 20 8 (r4_1 hr3998 (R.symmF u0) (R.symmF u21) (R.symmF u3) (R.symmF u16) (R.symmF u2)); R.transC (R.symm 8 13 u22) u23 u12

theorem bad24_43 : ¬ PathGood 2 4 (codeToTourney 7 264226) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 264226 c
  have hm4011 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4105 : R.eq 0 1 = false := hm2_of hnomono 1 0 2 rfl
  have hm4142 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4054 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4064 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4130 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4028 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4072 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4115 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm4006 : R.eq 11 16 = false := R.symmF (hm2_of hnomono 6 1 5 rfl)
  have hm4080 : R.eq 16 18 = false := R.symmF (hm2_of hnomono 3 6 1 rfl)
  have hm4125 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4004 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4017 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4073 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4158 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm4009 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4036 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4076 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm4139 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4019 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4045 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4109 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4113 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4116 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4131 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4133 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4138 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hm4147 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4159 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4163 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4044 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4126 : R.eq 1 2 = false := hm2_of hnomono 0 2 1 rfl
  have hm4182 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4030 : R.eq 5 17 = false := R.symmF (hm2_of hnomono 6 2 3 rfl)
  have hm4077 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4091 : R.eq 4 5 = false := R.symmF (hm2_of hnomono 2 3 1 rfl)
  have hm4144 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4104 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4117 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4127 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hr4025 : R.eq 14 7 = false → R.eq 14 0 = false → R.eq 14 1 = false → R.eq 7 0 = false → R.eq 7 1 = false → R.eq 0 1 = false → False := hr4_of hnorain 5 4 1 0 2 rfl
  have hr4057 : R.eq 14 9 = false → R.eq 14 4 = false → R.eq 14 0 = false → R.eq 9 4 = false → R.eq 9 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 5 4 3 1 0 rfl
  have hr4058 : R.eq 18 17 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 3 6 2 1 0 rfl
  have hr4070 : R.eq 18 16 = false → R.eq 18 11 = false → R.eq 18 14 = false → R.eq 16 11 = false → R.eq 16 14 = false → R.eq 11 14 = false → False := hr4_of hnorain 3 6 1 5 4 rfl
  have hr4086 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4119 : R.eq 7 0 = false → R.eq 7 1 = false → R.eq 7 5 = false → R.eq 0 1 = false → R.eq 0 5 = false → R.eq 1 5 = false → False := hr4_of hnorain 4 1 0 2 3 rfl
  have hr4120 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 6 5 4 0 rfl
  have hr4121 : R.eq 20 14 = false → R.eq 20 6 = false → R.eq 20 1 = false → R.eq 14 6 = false → R.eq 14 1 = false → R.eq 6 1 = false → False := hr4_of hnorain 6 5 4 0 2 rfl
  have hr4128 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 6 5 4 1 rfl
  have hr4151 : R.eq 1 5 = false → R.eq 1 18 = false → R.eq 1 19 = false → R.eq 5 18 = false → R.eq 5 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 0 2 3 6 4 rfl
  have hr4046 : R.eq 7 11 = false → R.eq 7 13 = false → R.eq 7 18 = false → R.eq 11 13 = false → R.eq 11 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 1 5 3 6 rfl
  have hr4098 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 8 = false → R.eq 18 19 = false → R.eq 18 8 = false → R.eq 19 8 = false → False := hr4_of hnorain 5 3 6 4 2 rfl
  have hr3999 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 6 5 4 2 3 rfl
  have hr4037 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 1 = false → R.eq 13 3 = false → R.eq 13 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 6 5 3 0 2 rfl
  have hr4041 : R.eq 14 8 = false → R.eq 14 2 = false → R.eq 14 0 = false → R.eq 8 2 = false → R.eq 8 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 5 4 2 1 0 rfl
  have hr4002 : R.eq 14 9 = false → R.eq 14 3 = false → R.eq 14 1 = false → R.eq 9 3 = false → R.eq 9 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 5 4 3 0 2 rfl
  have hr3993 : R.eq 14 9 = false → R.eq 14 18 = false → R.eq 14 17 = false → R.eq 9 18 = false → R.eq 9 17 = false → R.eq 18 17 = false → False := hr4_of hnorain 5 4 3 6 2 rfl
  have hr4014 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 11 = false → R.eq 9 4 = false → R.eq 9 11 = false → R.eq 4 11 = false → False := hr4_of hnorain 6 4 3 1 5 rfl
  have hr4008 : R.eq 7 11 = false → R.eq 7 13 = false → R.eq 7 3 = false → R.eq 11 13 = false → R.eq 11 3 = false → R.eq 13 3 = false → False := hr4_of hnorain 4 1 5 3 0 rfl
  have c4188 : R.eq 0 14 = false → R.eq 1 7 = false → R.eq 1 14 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4105; let u2 := hm4142; hr4025 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4201 : R.eq 0 9 = false → R.eq 0 14 = false → R.eq 4 14 = false → False := fun a0 a1 a2 => let u0 := hm4054; let u1 := hm4064; let u2 := hm4130; hr4057 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4202 : R.eq 0 17 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4028; let u1 := hm4072; let u2 := hm4115; hr4058 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4209 : R.eq 11 18 = false → R.eq 14 16 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4006; let u1 := hm4080; let u2 := hm4125; hr4070 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4218 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4017; let u2 := hm4073; hr4086 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4238 : R.eq 0 5 = false → R.eq 1 7 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm4011; let u1 := hm4105; let u2 := hm4158; hr4119 (R.symmF u0) (R.symmF a1) (R.symmF a2) u1 a0 u2
  have c4239 : R.eq 6 18 = false → R.eq 6 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4009; let u2 := hm4017; hr4120 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4240 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4009; let u2 := hm4036; hr4121 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4244 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4017; let u2 := hm4142; hr4128 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4258 : R.eq 1 18 = false → R.eq 1 19 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4076; let u1 := hm4139; let u2 := hm4158; hr4151 u2 a0 a1 u0 a2 u1
  have c4285 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4004; let u1 := hm4019; let u2 := hm4045; let u3 := hm4073; let u4 := hm4076; let u5 := hm4109; let u6 := hm4113; let u7 := hm4116; let u8 := hm4125; let u9 := hm4131; let u10 := hm4133; let u11 := hm4138; let u12 := hm4139; let u13 := hm4142; let u14 := hm4147; let u15 := hm4158; let u16 := hm4159; let u17 := hm4163; let u18 := R.transF1 (R.symm 14 18 a0) u13; let u19 := R.transF1 (R.symm 14 18 a0) u8; let u20 := R.transF1 a0 u4; let u21 := R.transF1 (R.symm 14 18 a0) u3; let u22 := R.transF1 (R.symm 19 20 a1) u7; let u23 := r4_1 hr4046 u14 u18 u11 u19 u6; let u24 := R.transF2 u23 u1; let u25 := R.symm 13 8 (r4_2 hr4098 u6 u24 u12 (R.symmF u21) (R.symmF u9)); let u26 := R.transF2 (R.symm 8 13 u25) u16; let u27 := R.symm 20 5 (r4_2 hr3999 (R.symmF u0) (R.symmF u26) (R.symmF u3) (R.symmF u20) (R.symmF u2)); let u28 := R.transF1 (R.symm 5 20 u27) u15; let u29 := R.transF1 (R.symm 5 20 u27) u5; let u30 := R.symm 13 1 (r4_4 hr4037 (R.symmF u16) (R.symmF u29) (R.symmF u28) (R.symmF u10) (R.symmF u17)); let u31 := R.transF2 (R.symm 1 13 u30) u6; let u32 := R.transF1 a0 u31; c4240 u32 u28 u22
  have c4286 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4019; let u1 := hm4036; let u2 := hm4044; let u3 := hm4045; let u4 := hm4072; let u5 := hm4073; let u6 := hm4076; let u7 := hm4080; let u8 := hm4105; let u9 := hm4116; let u10 := hm4125; let u11 := hm4126; let u12 := hm4142; let u13 := hm4147; let u14 := hm4158; let u15 := hm4182; let u16 := of_t (fun u_h => c4285 u_h a0); let u17 := R.transF1 (R.symm 19 20 a0) u9; let u18 := R.transF1 (R.symm 19 20 a0) u0; let u19 := of_f (fun u_h => c4239 u_h u17 u16); let u20 := of_f (fun u_h => c4244 u_h u18 u16); let u21 := R.transF1 u20 u6; let u22 := R.transF1 (R.symm 6 18 u19) u1; let u23 := R.transF1 (R.symm 7 18 u20) (R.symmF u13); let u24 := of_f (fun u_h => c4209 u23 u_h u16); let u25 := R.transF1 u24 u15; let u26 := R.transF1 u20 u22; let u27 := of_f (fun u_h => c4238 u_h u26 u21); let u28 := of_f (fun u_h => c4188 u25 u26 u_h); let u29 := R.transF2 (R.symm 0 5 u27) u3; let u30 := R.transF1 (R.symm 1 14 u28) (R.symmF u11); hr4041 (R.symmF u5) (R.symmF u30) (R.symmF u25) (R.symmF u2) (R.symmF u29) (R.symmF u4)
  have c4287 : R.eq 5 20 = true → R.eq 13 19 = false → False := fun a0 a1 => let u0 := hm4109; let u1 := hm4113; let u2 := hm4133; let u3 := hm4158; let u4 := hm4159; let u5 := hm4163; let u6 := of_t (fun u_h => c4286 u_h); let u7 := R.transF2 (R.symm 5 20 a0) (R.symmF u6); let u8 := R.transF1 (R.symm 5 20 a0) u3; let u9 := R.transF1 (R.symm 5 20 a0) u0; let u10 := R.symm 13 1 (r4_4 hr4037 (R.symmF u4) (R.symmF u9) (R.symmF u8) (R.symmF u2) (R.symmF u5)); let u11 := R.transF2 (R.symm 1 13 u10) a1; let u12 := R.transF2 (R.symm 1 13 u10) u1; c4258 u12 u11 u7
  have c4288 : R.eq 8 20 = false → R.eq 5 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4030; let u2 := hm4044; let u3 := hm4045; let u4 := hm4064; let u5 := hm4072; let u6 := hm4073; let u7 := hm4077; let u8 := hm4091; let u9 := hm4105; let u10 := hm4109; let u11 := hm4115; let u12 := hm4130; let u13 := hm4144; let u14 := hm4158; let u15 := hm4163; let u16 := R.symm 14 5 (r4_4 hr3999 (R.symmF u0) (R.symmF a0) (R.symmF a1) (R.symmF u6) (R.symmF u3)); let u17 := of_f (fun u_h => c4218 u_h a0 a2); let u18 := R.transF1 (R.symm 5 14 u16) u14; let u19 := R.transF1 (R.symm 5 14 u16) u10; let u20 := R.transF2 u16 u1; let u21 := R.transF1 (R.symm 5 14 u16) u8; let u22 := R.transF1 (R.symm 8 18 u17) u2; let u23 := R.symm 9 1 (r4_4 hr4002 (R.symmF u4) (R.symmF u19) (R.symmF u18) (R.symmF u7) (R.symmF u15)); let u24 := r4_4 hr3993 (R.symmF u4) a2 u20 u13 (R.symmF u11); let u25 := R.transF1 (R.symm 1 9 u23) u9; let u26 := R.transF1 (R.symm 9 17 u24) u25; let u27 := of_f (fun u_h => c4201 u25 u_h u21); let u28 := of_f (fun u_h => c4202 u26 u_h u22); R.transC (R.symm 0 14 u27) u28 a2
  have c4289 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4017; let u1 := hm4113; let u2 := hm4131; let u3 := hm4139; let u4 := hm4159; let u5 := of_t (fun u_h => c4287 u_h a0); let u6 := of_f (fun u_h => c4288 u_h u5 a1); let u7 := R.transF2 (R.symm 8 20 u6) (R.symmF u4); let u8 := R.symm 18 8 (r4_4 hr4098 u1 a0 (R.symmF u7) u3 (R.symmF u2)); R.transC (R.symm 8 18 u8) u6 u0
  have c4290 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4019; let u1 := hm4044; let u2 := hm4045; let u3 := hm4054; let u4 := hm4072; let u5 := hm4073; let u6 := hm4076; let u7 := hm4077; let u8 := hm4080; let u9 := hm4104; let u10 := hm4105; let u11 := hm4113; let u12 := hm4117; let u13 := hm4125; let u14 := hm4126; let u15 := hm4127; let u16 := hm4133; let u17 := hm4138; let u18 := hm4142; let u19 := hm4144; let u20 := hm4147; let u21 := hm4158; let u22 := hm4163; let u23 := hm4182; let u24 := of_f (fun u_h => c4289 u_h a0); let u25 := R.transF1 u24 u0; let u26 := R.transF1 (R.symm 13 19 u24) u17; let u27 := R.transF1 (R.symm 13 19 u24) u12; let u28 := r4_4 hr4014 (R.symmF u15) (R.symmF u27) (R.symmF u26) (R.symmF u3) u9; let u29 := R.transF1 (R.symm 9 11 u28) u7; let u30 := R.transF2 u28 u19; let u31 := r4_2 hr4046 u20 u25 u17 u30 u11; let u32 := R.symm 7 3 (r4_2 hr4008 u20 u25 u17 (R.symmF u29) (R.symmF u16)); let u33 := of_f (fun u_h => c4209 u30 u_h a0); let u34 := R.transF1 u31 u6; let u35 := R.transF1 (R.symm 3 7 u32) u22; let u36 := R.transF1 u33 u23; let u37 := of_f (fun u_h => c4238 u_h u35 u34); let u38 := of_f (fun u_h => c4188 u36 u35 u_h); let u39 := R.transF2 (R.symm 0 5 u37) u2; let u40 := R.transF1 (R.symm 1 14 u38) (R.symmF u14); hr4041 (R.symmF u5) (R.symmF u40) (R.symmF u36) (R.symmF u1) (R.symmF u39) (R.symmF u4)
  exact let u0 := hm4004; let u1 := hm4019; let u2 := hm4045; let u3 := hm4073; let u4 := hm4076; let u5 := hm4113; let u6 := hm4125; let u7 := hm4131; let u8 := hm4138; let u9 := hm4139; let u10 := hm4142; let u11 := hm4147; let u12 := hm4159; let u13 := of_f (fun u_h => c4290 u_h); let u14 := R.transF1 (R.symm 14 18 u13) u10; let u15 := R.transF1 (R.symm 14 18 u13) u6; let u16 := R.transF1 u13 u4; let u17 := R.transF1 (R.symm 14 18 u13) u3; let u18 := r4_1 hr4046 u11 u14 u8 u15 u5; let u19 := R.transF2 u18 u1; let u20 := of_t (fun u_h => c4287 u_h u19); let u21 := R.symm 13 8 (r4_2 hr4098 u5 u19 u9 (R.symmF u17) (R.symmF u7)); let u22 := R.symm 20 8 (r4_1 hr3999 (R.symmF u0) (R.symmF u20) (R.symmF u3) (R.symmF u16) (R.symmF u2)); R.transC (R.symm 8 13 u21) u22 u12

theorem bad24_44 : ¬ PathGood 2 4 (codeToTourney 7 264288) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 264288 c
  have hm4046 : R.eq 5 8 = false := R.symmF (hm2_of hnomono 4 2 3 rfl)
  have hm4076 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4079 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm4025 : R.eq 2 17 = false := R.symmF (hm2_of hnomono 6 2 1 rfl)
  have hm4075 : R.eq 0 2 = false := R.symmF (hm2_of hnomono 2 1 0 rfl)
  have hm4125 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm4001 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4032 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4014 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4036 : R.eq 1 6 = false := hm2_of hnomono 2 0 4 rfl
  have hm4160 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4165 : R.eq 6 9 = false := hm2_of hnomono 0 4 3 rfl
  have hm4108 : R.eq 11 12 = false := hm2_of hnomono 1 5 2 rfl
  have hm4163 : R.eq 7 11 = false := hm2_of hnomono 4 1 5 rfl
  have hm4168 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4013 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4132 : R.eq 11 14 = false := hm2_of hnomono 1 5 4 rfl
  have hm4029 : R.eq 3 6 = false := hm2_of hnomono 3 0 4 rfl
  have hm4141 : R.eq 6 7 = false := hm2_of hnomono 0 4 1 rfl
  have hm4017 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4155 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4126 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4139 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4184 : R.eq 0 6 = false := hm2_of hnomono 1 0 4 rfl
  have hm4044 : R.eq 2 8 = false := R.symmF (hm2_of hnomono 4 2 1 rfl)
  have hm4056 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4069 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4112 : R.eq 6 8 = false := hm2_of hnomono 0 4 2 rfl
  have hm4124 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4174 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4072 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4154 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4158 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4006 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4113 : R.eq 4 11 = false := hm2_of hnomono 3 1 5 rfl
  have hm4117 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4140 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4145 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4153 : R.eq 11 13 = false := hm2_of hnomono 1 5 3 rfl
  have hr4050 : R.eq 14 8 = false → R.eq 14 5 = false → R.eq 14 18 = false → R.eq 8 5 = false → R.eq 8 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 5 4 2 3 6 rfl
  have hr4062 : R.eq 18 17 = false → R.eq 18 2 = false → R.eq 18 0 = false → R.eq 17 2 = false → R.eq 17 0 = false → R.eq 2 0 = false → False := hr4_of hnorain 3 6 2 1 0 rfl
  have hr4074 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4088 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4109 : R.eq 1 6 = false → R.eq 1 9 = false → R.eq 1 18 = false → R.eq 6 9 = false → R.eq 6 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 2 0 4 3 6 rfl
  have hr4148 : R.eq 7 11 = false → R.eq 7 12 = false → R.eq 7 5 = false → R.eq 11 12 = false → R.eq 11 5 = false → R.eq 12 5 = false → False := hr4_of hnorain 4 1 5 2 3 rfl
  have hr4152 : R.eq 18 17 = false → R.eq 18 1 = false → R.eq 18 6 = false → R.eq 17 1 = false → R.eq 17 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 3 6 2 0 4 rfl
  have hr4159 : R.eq 11 14 = false → R.eq 11 8 = false → R.eq 11 5 = false → R.eq 14 8 = false → R.eq 14 5 = false → R.eq 8 5 = false → False := hr4_of hnorain 1 5 4 2 3 rfl
  have hr4177 : R.eq 3 6 = false → R.eq 3 7 = false → R.eq 3 11 = false → R.eq 6 7 = false → R.eq 6 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 3 0 4 1 5 rfl
  have hr4193 : R.eq 18 19 = false → R.eq 18 7 = false → R.eq 18 11 = false → R.eq 19 7 = false → R.eq 19 11 = false → R.eq 7 11 = false → False := hr4_of hnorain 3 6 4 1 5 rfl
  have hr4198 : R.eq 13 4 = false → R.eq 13 0 = false → R.eq 13 6 = false → R.eq 4 0 = false → R.eq 4 6 = false → R.eq 0 6 = false → False := hr4_of hnorain 5 3 1 0 4 rfl
  have hr4101 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr4033 : R.eq 20 12 = false → R.eq 20 1 = false → R.eq 20 6 = false → R.eq 12 1 = false → R.eq 12 6 = false → R.eq 1 6 = false → False := hr4_of hnorain 6 5 2 0 4 rfl
  have hr4047 : R.eq 7 11 = false → R.eq 7 13 = false → R.eq 7 18 = false → R.eq 11 13 = false → R.eq 11 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 1 5 3 6 rfl
  have c4211 : R.eq 5 14 = false → R.eq 8 18 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4046; let u1 := hm4076; let u2 := hm4079; hr4050 (R.symmF u1) (R.symmF a0) a2 (R.symmF u0) a1 u2
  have c4219 : R.eq 0 17 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4025; let u1 := hm4075; let u2 := hm4125; hr4062 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4227 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4032; let u2 := hm4076; hr4074 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4236 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4014; let u2 := hm4076; hr4088 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4251 : R.eq 1 9 = false → R.eq 1 18 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4036; let u1 := hm4160; let u2 := hm4165; hr4109 u0 a0 a1 u2 a2 u1
  have c4276 : R.eq 5 7 = false → R.eq 7 12 = false → R.eq 5 11 = false → False := fun a0 a1 a2 => let u0 := hm4108; let u1 := hm4163; let u2 := hm4168; hr4148 u1 a1 (R.symmF a0) u0 (R.symmF a2) (R.symmF u2)
  have c4280 : R.eq 1 18 = false → R.eq 6 17 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4013; let u1 := hm4036; let u2 := hm4125; hr4152 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4283 : R.eq 5 11 = false → R.eq 8 11 = false → R.eq 5 14 = false → False := fun a0 a1 a2 => let u0 := hm4046; let u1 := hm4076; let u2 := hm4132; hr4159 u2 (R.symmF a1) (R.symmF a0) (R.symmF u1) (R.symmF a2) (R.symmF u0)
  have c4296 : R.eq 3 7 = false → R.eq 3 11 = false → R.eq 6 11 = false → False := fun a0 a1 a2 => let u0 := hm4029; let u1 := hm4141; let u2 := hm4163; hr4177 u0 a0 a1 u1 a2 u2
  have c4311 : R.eq 7 18 = false → R.eq 11 18 = false → R.eq 11 19 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4155; let u2 := hm4163; hr4193 u1 (R.symmF a0) (R.symmF a1) (R.symmF u0) (R.symmF a2) u2
  have c4316 : R.eq 0 13 = false → R.eq 4 6 = false → R.eq 6 13 = false → False := fun a0 a1 a2 => let u0 := hm4126; let u1 := hm4139; let u2 := hm4184; hr4198 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) a1 u2
  have c4322 : R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4014; let u1 := hm4032; let u2 := hm4044; let u3 := hm4056; let u4 := hm4069; let u5 := hm4075; let u6 := hm4076; let u7 := hm4112; let u8 := hm4124; let u9 := hm4125; let u10 := hm4126; let u11 := hm4139; let u12 := hm4160; let u13 := hm4165; let u14 := hm4174; let u15 := hm4184; let u16 := of_f (fun u_h => c4236 u_h a0 a1); let u17 := R.transF1 (R.symm 8 18 u16) u1; let u18 := R.transF1 (R.symm 8 18 u16) u7; let u19 := R.transF1 (R.symm 8 18 u16) u2; let u20 := of_f (fun u_h => c4251 u_h u17 u18); let u21 := of_f (fun u_h => c4280 u17 u_h u18); let u22 := R.transF2 (R.symm 1 9 u20) u4; let u23 := R.transF2 (R.symm 1 9 u20) (R.symmF u3); let u24 := R.transF1 (R.symm 6 17 u21) u15; let u25 := of_f (fun u_h => c4227 u22 u_h a0); let u26 := of_f (fun u_h => c4219 u24 u_h u19); let u27 := R.transF1 (R.symm 1 20 u25) (R.symmF u23); let u28 := R.transF2 (R.symm 0 18 u26) u0; let u29 := R.transF2 (R.symm 0 18 u26) (R.symmF u8); hr4101 (R.symmF u14) (R.symmF u27) (R.symmF u28) (R.symmF u10) (R.symmF u29) (R.symmF u11)
  have c4323 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4014; let u1 := hm4032; let u2 := hm4036; let u3 := hm4072; let u4 := hm4076; let u5 := hm4079; let u6 := hm4112; let u7 := hm4132; let u8 := hm4141; let u9 := hm4154; let u10 := hm4158; let u11 := hm4163; let u12 := hm4168; let u13 := of_f (fun u_h => c4322 u_h a0); let u14 := R.transF1 (R.symm 8 20 u13) u1; let u15 := R.transF1 (R.symm 8 20 u13) u6; let u16 := R.transF2 (R.symm 8 20 u13) (R.symmF u0); let u17 := R.symm 12 6 (r4_4 hr4033 (R.symmF u3) (R.symmF u14) (R.symmF u15) (R.symmF u9) u2); let u18 := of_f (fun u_h => c4211 u_h u16 a0); let u19 := R.transF1 (R.symm 6 12 u17) (R.symmF u8); let u20 := R.transF2 (R.symm 5 14 u18) (R.symmF u10); let u21 := R.transF2 (R.symm 5 14 u18) (R.symmF u7); c4276 u20 u19 u21
  exact let u0 := hm4006; let u1 := hm4079; let u2 := hm4113; let u3 := hm4117; let u4 := hm4124; let u5 := hm4132; let u6 := hm4140; let u7 := hm4141; let u8 := hm4145; let u9 := hm4153; let u10 := hm4158; let u11 := hm4163; let u12 := of_f (fun u_h => c4323 u_h); let u13 := R.transF1 u12 u1; let u14 := R.transF1 (R.symm 14 18 u12) u10; let u15 := R.transF1 (R.symm 14 18 u12) u5; let u16 := r4_1 hr4047 u11 u14 u9 u15 u4; let u17 := of_f (fun u_h => c4311 u14 u15 u_h); let u18 := R.transF1 (R.symm 7 13 u16) u0; let u19 := R.transF1 u16 u8; let u20 := R.transF1 (R.symm 7 13 u16) u7; let u21 := R.transF1 u17 u6; let u22 := of_f (fun u_h => c4316 u18 u_h u20); let u23 := of_f (fun u_h => c4283 u_h u21 u13); let u24 := R.transF2 u22 u2; let u25 := R.transF1 (R.symm 5 11 u23) u3; c4296 u19 u25 u24

theorem bad24_45 : ¬ PathGood 2 4 (codeToTourney 7 262429) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 262429 c
  have hm4032 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4044 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4153 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4018 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4035 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4062 : R.eq 3 18 = false := hm2_of hnomono 0 3 6 rfl
  have hm4041 : R.eq 4 18 = false := hm2_of hnomono 1 3 6 rfl
  have hm4043 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4106 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4002 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4081 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4097 : R.eq 0 10 = false := R.symmF (hm2_of hnomono 5 0 1 rfl)
  have hm4021 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4087 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4149 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4140 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4167 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4078 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4148 : R.eq 1 12 = false := R.symmF (hm2_of hnomono 5 2 0 rfl)
  have hm4000 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4068 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4137 : R.eq 1 2 = false := R.symmF (hm2_of hnomono 1 2 0 rfl)
  have hm4063 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4088 : R.eq 16 18 = false := R.symmF (hm2_of hnomono 3 6 1 rfl)
  have hm4001 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4076 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4098 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4005 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4121 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4010 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hm4047 : R.eq 5 8 = false := hm2_of hnomono 3 2 4 rfl
  have hm4159 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4124 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4003 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4017 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4045 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm4096 : R.eq 4 5 = false := hm2_of hnomono 1 3 2 rfl
  have hm4110 : R.eq 8 17 = false := R.symmF (hm2_of hnomono 6 2 4 rfl)
  have hm4123 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm4151 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4162 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4138 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4031 : R.eq 4 16 = false := R.symmF (hm2_of hnomono 6 1 3 rfl)
  have hm4108 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hm4109 : R.eq 0 1 = false := R.symmF (hm2_of hnomono 2 0 1 rfl)
  have hm4100 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4115 : R.eq 3 5 = false := hm2_of hnomono 0 3 2 rfl
  have hr4040 : R.eq 12 8 = false → R.eq 12 9 = false → R.eq 12 18 = false → R.eq 8 9 = false → R.eq 8 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 5 2 4 3 6 rfl
  have hr4073 : R.eq 6 3 = false → R.eq 6 18 = false → R.eq 6 20 = false → R.eq 3 18 = false → R.eq 3 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 4 0 3 6 5 rfl
  have hr4077 : R.eq 7 4 = false → R.eq 7 18 = false → R.eq 7 20 = false → R.eq 4 18 = false → R.eq 4 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 4 1 3 6 5 rfl
  have hr4090 : R.eq 12 8 = false → R.eq 12 6 = false → R.eq 12 3 = false → R.eq 8 6 = false → R.eq 8 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 5 2 4 0 3 rfl
  have hr4093 : R.eq 20 10 = false → R.eq 20 0 = false → R.eq 20 2 = false → R.eq 10 0 = false → R.eq 10 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 6 5 0 1 2 rfl
  have hr4094 : R.eq 18 19 = false → R.eq 18 7 = false → R.eq 18 2 = false → R.eq 19 7 = false → R.eq 19 2 = false → R.eq 7 2 = false → False := hr4_of hnorain 3 6 4 1 2 rfl
  have hr4116 : R.eq 8 6 = false → R.eq 8 0 = false → R.eq 8 4 = false → R.eq 6 0 = false → R.eq 6 4 = false → R.eq 0 4 = false → False := hr4_of hnorain 2 4 0 1 3 rfl
  have hr4119 : R.eq 18 20 = false → R.eq 18 12 = false → R.eq 18 1 = false → R.eq 20 12 = false → R.eq 20 1 = false → R.eq 12 1 = false → False := hr4_of hnorain 3 6 5 2 0 rfl
  have hr4120 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 1 = false → R.eq 11 2 = false → R.eq 11 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 6 5 1 2 0 rfl
  have hr4127 : R.eq 18 16 = false → R.eq 18 2 = false → R.eq 18 1 = false → R.eq 16 2 = false → R.eq 16 1 = false → R.eq 2 1 = false → False := hr4_of hnorain 3 6 1 2 0 rfl
  have hr4129 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 5 = false → R.eq 14 9 = false → R.eq 14 5 = false → R.eq 9 5 = false → False := hr4_of hnorain 6 5 4 3 2 rfl
  have hr4130 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 6 = false → R.eq 20 14 = false → R.eq 20 6 = false → R.eq 14 6 = false → False := hr4_of hnorain 3 6 5 4 0 rfl
  have hr4157 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 3 6 4 1 rfl
  have hr4165 : R.eq 8 9 = false → R.eq 8 18 = false → R.eq 8 20 = false → R.eq 9 18 = false → R.eq 9 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 2 4 3 6 5 rfl
  have hr4166 : R.eq 20 13 = false → R.eq 20 5 = false → R.eq 20 8 = false → R.eq 13 5 = false → R.eq 13 8 = false → R.eq 5 8 = false → False := hr4_of hnorain 6 5 3 2 4 rfl
  have hr4168 : R.eq 8 6 = false → R.eq 8 3 = false → R.eq 8 18 = false → R.eq 6 3 = false → R.eq 6 18 = false → R.eq 3 18 = false → False := hr4_of hnorain 2 4 0 3 6 rfl
  have hr4172 : R.eq 13 5 = false → R.eq 13 8 = false → R.eq 13 6 = false → R.eq 5 8 = false → R.eq 5 6 = false → R.eq 8 6 = false → False := hr4_of hnorain 5 3 2 4 0 rfl
  have hr4178 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 6 = false → R.eq 18 19 = false → R.eq 18 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 5 3 6 4 0 rfl
  have hr4059 : R.eq 7 2 = false → R.eq 7 1 = false → R.eq 7 3 = false → R.eq 2 1 = false → R.eq 2 3 = false → R.eq 1 3 = false → False := hr4_of hnorain 4 1 2 0 3 rfl
  have hr3999 : R.eq 18 17 = false → R.eq 18 8 = false → R.eq 18 7 = false → R.eq 17 8 = false → R.eq 17 7 = false → R.eq 8 7 = false → False := hr4_of hnorain 3 6 2 4 1 rfl
  have hr3994 : R.eq 13 18 = false → R.eq 13 17 = false → R.eq 13 1 = false → R.eq 18 17 = false → R.eq 18 1 = false → R.eq 17 1 = false → False := hr4_of hnorain 5 3 6 2 0 rfl
  have hr3991 : R.eq 14 6 = false → R.eq 14 3 = false → R.eq 14 18 = false → R.eq 6 3 = false → R.eq 6 18 = false → R.eq 3 18 = false → False := hr4_of hnorain 5 4 0 3 6 rfl
  have hr4107 : R.eq 18 19 = false → R.eq 18 6 = false → R.eq 18 0 = false → R.eq 19 6 = false → R.eq 19 0 = false → R.eq 6 0 = false → False := hr4_of hnorain 3 6 4 0 1 rfl
  have hr4028 : R.eq 1 3 = false → R.eq 1 18 = false → R.eq 1 19 = false → R.eq 3 18 = false → R.eq 3 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 2 0 3 6 4 rfl
  have hr4014 : R.eq 12 1 = false → R.eq 12 3 = false → R.eq 12 18 = false → R.eq 1 3 = false → R.eq 1 18 = false → R.eq 3 18 = false → False := hr4_of hnorain 5 2 0 3 6 rfl
  have c4191 : R.eq 8 18 = false → R.eq 9 12 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4032; let u1 := hm4044; let u2 := hm4153; hr4040 (R.symmF u1) (R.symmF a1) a2 u0 a0 u2
  have c4210 : R.eq 3 20 = false → R.eq 6 18 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4035; let u2 := hm4062; hr4073 (R.symmF u1) a1 a2 u2 a0 u0
  have c4213 : R.eq 4 20 = false → R.eq 7 18 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4041; let u2 := hm4043; hr4077 (R.symmF u2) a1 a2 u1 a0 u0
  have c4221 : R.eq 3 8 = false → R.eq 3 12 = false → R.eq 6 12 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4044; let u2 := hm4106; hr4090 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u0)
  have c4223 : R.eq 0 20 = false → R.eq 2 10 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4002; let u1 := hm4081; let u2 := hm4097; hr4093 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4224 : R.eq 2 18 = false → R.eq 2 19 = false → R.eq 7 18 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4087; let u2 := hm4149; hr4094 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4236 : R.eq 0 8 = false → R.eq 4 6 = false → R.eq 4 8 = false → False := fun a0 a1 a2 => let u0 := hm4106; let u1 := hm4140; let u2 := hm4167; hr4116 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u1
  have c4239 : R.eq 1 18 = false → R.eq 1 20 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4078; let u2 := hm4148; hr4119 u0 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u2)
  have c4240 : R.eq 1 11 = false → R.eq 1 20 = false → R.eq 2 20 = false → False := fun a0 a1 a2 => let u0 := hm4000; let u1 := hm4068; let u2 := hm4137; hr4120 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4244 : R.eq 1 16 = false → R.eq 1 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4063; let u1 := hm4088; let u2 := hm4137; hr4127 (R.symmF u1) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u2)
  have c4246 : R.eq 5 14 = false → R.eq 5 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4076; let u2 := hm4098; hr4129 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u2)
  have c4247 : R.eq 6 18 = false → R.eq 6 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4005; let u2 := hm4018; hr4130 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4266 : R.eq 7 13 = false → R.eq 7 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4121; let u2 := hm4149; hr4157 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c4271 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4032; let u2 := hm4153; hr4165 u1 a0 a1 u2 a2 u0
  have c4272 : R.eq 5 20 = false → R.eq 8 13 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4047; let u2 := hm4159; hr4166 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4273 : R.eq 3 8 = false → R.eq 6 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4035; let u1 := hm4062; let u2 := hm4106; hr4168 (R.symmF u2) (R.symmF a0) a2 (R.symmF u0) a1 u1
  have c4277 : R.eq 5 6 = false → R.eq 6 13 = false → R.eq 8 13 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4047; let u2 := hm4106; hr4172 (R.symmF u0) (R.symmF a2) (R.symmF a1) u1 a0 (R.symmF u2)
  have c4283 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4121; let u1 := hm4124; let u2 := hm4149; hr4178 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c4288 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4003; let u1 := hm4005; let u2 := hm4017; let u3 := hm4021; let u4 := hm4035; let u5 := hm4045; let u6 := hm4087; let u7 := hm4096; let u8 := hm4106; let u9 := hm4110; let u10 := hm4123; let u11 := hm4124; let u12 := hm4137; let u13 := hm4149; let u14 := hm4151; let u15 := hm4159; let u16 := hm4162; let u17 := R.transF1 (R.symm 14 18 a0) u1; let u18 := R.transF1 (R.symm 14 18 a0) u14; let u19 := R.transF1 (R.symm 19 20 a1) u11; let u20 := R.transF1 a1 u15; let u21 := R.transF1 (R.symm 19 20 a1) u3; let u22 := of_f (fun u_h => c4283 u_h u17 u20); let u23 := of_f (fun u_h => c4213 u_h u18 u21); let u24 := of_f (fun u_h => c4266 u_h u18 u20); let u25 := of_f (fun u_h => c4210 u_h u17 u19); let u26 := R.transF1 (R.symm 6 13 u22) u4; let u27 := R.transF1 (R.symm 6 13 u22) (R.symmF u8); let u28 := R.transF1 (R.symm 4 20 u23) (R.symmF u7); let u29 := of_f (fun u_h => c4272 u28 u27 u_h); let u30 := R.transF1 u24 u26; let u31 := R.trans 3 20 19 u25 (R.symm 19 20 a1); let u32 := R.trans 3 20 8 u25 (R.symm 8 20 u29); let u33 := R.transF1 u32 u5; let u34 := R.transF1 (R.symm 3 19 u31) u33; let u35 := R.symm 7 1 (r4_1 hr4059 (R.symmF u6) (R.symmF u30) (R.symmF u12) u33 u16); let u36 := of_f (fun u_h => c4224 u_h u34 u18); let u37 := R.transF2 u35 u2; let u38 := R.transF1 (R.symm 2 18 u36) (R.symmF u5); hr3999 (R.symmF u10) (R.symmF u38) (R.symmF u18) (R.symmF u9) (R.symmF u37) (R.symmF u0)
  have c4289 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4005; let u1 := hm4047; let u2 := hm4106; let u3 := hm4121; let u4 := hm4124; let u5 := hm4138; let u6 := hm4159; let u7 := of_t (fun u_h => c4288 u_h a0); let u8 := R.transF1 (R.symm 19 20 a0) u4; let u9 := R.transF1 (R.symm 19 20 a0) u5; let u10 := of_f (fun u_h => c4247 u_h u8 u7); let u11 := R.transF2 (R.symm 6 18 u10) (R.symmF u3); let u12 := R.transF1 (R.symm 6 18 u10) (R.symmF u2); let u13 := of_f (fun u_h => c4271 u12 u_h u9); let u14 := R.transF2 (R.symm 8 20 u13) (R.symmF u6); let u15 := R.transF1 (R.symm 8 20 u13) u1; let u16 := of_f (fun u_h => c4277 u_h u11 u14); let u17 := of_f (fun u_h => c4246 u_h u15 u9); R.transC (R.symm 5 6 u16) u17 u0
  have c4291 : R.eq 9 20 = true → R.eq 13 19 = false → False := fun a0 _ => let u0 := hm4017; let u1 := hm4018; let u2 := hm4031; let u3 := hm4032; let u4 := hm4041; let u5 := hm4044; let u6 := hm4078; let u7 := hm4098; let u8 := hm4108; let u9 := hm4109; let u10 := hm4110; let u11 := hm4121; let u12 := hm4123; let u13 := hm4137; let u14 := hm4140; let u15 := hm4148; let u16 := hm4153; let u17 := hm4159; let u18 := hm4162; let u19 := hm4167; let u20 := R.transF2 (R.symm 9 20 a0) (R.symmF u6); let u21 := R.transF1 (R.symm 9 20 a0) u3; let u22 := R.transF1 (R.symm 9 20 a0) u7; let u23 := of_f (fun u_h => c4272 u22 u_h u21); let u24 := R.transF2 u23 u10; let u25 := R.transF2 (R.symm 8 13 u23) u11; let u26 := of_f (fun u_h => c4191 u25 u20 u_h); let u27 := R.transF1 (R.symm 12 18 u26) u15; let u28 := R.symm 13 1 (r4_2 hr3994 u11 u24 (R.symmF u12) (R.symmF u27) (R.symmF u0)); let u29 := R.transF1 (R.symm 1 13 u28) u9; let u30 := R.transF1 (R.symm 1 13 u28) (R.symmF u18); let u31 := R.transF2 (R.symm 1 13 u28) u17; let u32 := R.trans 1 13 8 u28 (R.symm 8 13 u23); let u33 := R.transF1 u23 u29; let u34 := R.transF1 u23 u30; let u35 := of_f (fun u_h => c4273 u34 u_h u25); let u36 := R.transF1 u35 u4; let u37 := of_f (fun u_h => c4236 u33 u36 u_h); let u38 := R.trans 1 8 4 u32 (R.symm 4 8 u37); let u39 := R.transF2 (R.symm 1 4 u38) u8; let u40 := R.transF2 (R.symm 1 4 u38) u2; let u41 := of_f (fun u_h => c4240 u39 u31 u_h); let u42 := of_f (fun u_h => c4244 u40 u27 u_h); R.transC (R.symm 2 18 u42) u41 u1
  have c4292 : R.eq 6 18 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4003; let u1 := hm4005; let u2 := hm4035; let u3 := hm4044; let u4 := hm4045; let u5 := hm4047; let u6 := hm4062; let u7 := hm4081; let u8 := hm4097; let u9 := hm4100; let u10 := hm4109; let u11 := hm4115; let u12 := hm4124; let u13 := hm4137; let u14 := hm4148; let u15 := hm4149; let u16 := hm4162; let u17 := hm4167; let u18 := of_t (fun u_h => c4289 u_h); let u19 := of_t (fun u_h => c4291 u_h a1); let u20 := R.symm 14 3 (r4_1 hr3991 (R.symmF u1) a2 (R.symmF u2) a0 u6); let u21 := R.transF1 (R.symm 3 14 u20) (R.symmF u11); let u22 := of_f (fun u_h => c4246 u21 u_h u19); let u23 := R.transF1 (R.symm 5 20 u22) (R.symmF u5); let u24 := of_f (fun u_h => c4271 u_h u23 u19); let u25 := R.transF1 (R.symm 8 18 u24) u4; let u26 := R.transF1 (R.symm 8 18 u24) u0; let u27 := R.transF1 (R.symm 8 18 u24) (R.symmF u3); let u28 := of_f (fun u_h => c4224 u25 u_h u26); let u29 := R.transF1 (R.symm 2 19 u28) u7; let u30 := R.symm 18 0 (r4_2 hr4107 u15 (R.symmF a0) (R.symmF u12) (R.symmF u29) (R.symmF u17)); let u31 := R.transF1 (R.symm 0 18 u30) (R.symmF u10); let u32 := of_f (fun u_h => c4239 u31 u_h u27); let u33 := R.transF1 (R.symm 1 20 u32) u10; let u34 := R.transF2 (R.symm 1 20 u32) (R.symmF u18); let u35 := R.transF1 (R.symm 1 20 u32) (R.symmF u13); let u36 := of_f (fun u_h => c4223 u33 u_h u35); let u37 := r4_4 hr4028 u16 u31 u34 u6 u15; let u38 := R.transF2 (R.symm 2 10 u36) (R.symmF u9); R.transC u28 (R.symm 3 19 u37) u38
  have c4293 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4005; let u1 := hm4047; let u2 := hm4106; let u3 := hm4121; let u4 := hm4159; let u5 := of_t (fun u_h => c4291 u_h a0); let u6 := of_f (fun u_h => c4292 u_h a0 a1); let u7 := R.transF1 (R.symm 6 18 u6) (R.symmF u2); let u8 := of_f (fun u_h => c4271 u7 u_h u5); let u9 := R.transF2 (R.symm 8 20 u8) (R.symmF u4); let u10 := R.transF1 (R.symm 8 20 u8) u1; let u11 := of_f (fun u_h => c4246 u_h u10 u5); let u12 := R.transF2 (R.symm 5 14 u11) (R.symmF u0); let u13 := of_f (fun u_h => c4277 u12 u_h u9); R.transC (R.symm 6 13 u13) u6 u3
  have c4294 : R.eq 9 20 = false → R.eq 6 13 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4005; let u1 := hm4047; let u2 := hm4159; let u3 := of_f (fun u_h => c4271 a2 u_h a0); let u4 := R.transF2 (R.symm 8 20 u3) (R.symmF u2); let u5 := R.transF1 (R.symm 8 20 u3) u1; let u6 := of_f (fun u_h => c4277 u_h a1 u4); let u7 := of_f (fun u_h => c4246 u_h u5 a0); R.transC (R.symm 5 6 u6) u7 u0
  have c4295 : R.eq 1 4 = true → R.eq 1 18 = false → R.eq 1 20 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4031; let u2 := hm4108; let u3 := hm4137; let u4 := R.transF2 (R.symm 1 4 a0) u2; let u5 := R.transF2 (R.symm 1 4 a0) u1; let u6 := of_f (fun u_h => c4240 u4 a2 u_h); let u7 := of_f (fun u_h => c4244 u5 a1 u_h); R.transC (R.symm 2 18 u7) u6 u0
  have c4296 : R.eq 8 18 = false → R.eq 6 13 = false → False := fun a0 a1 => let u0 := hm4017; let u1 := hm4032; let u2 := hm4041; let u3 := hm4044; let u4 := hm4078; let u5 := hm4098; let u6 := hm4109; let u7 := hm4110; let u8 := hm4121; let u9 := hm4123; let u10 := hm4140; let u11 := hm4148; let u12 := hm4153; let u13 := hm4159; let u14 := hm4162; let u15 := hm4167; let u16 := of_f (fun u_h => c4294 u_h a1 a0); let u17 := R.transF2 (R.symm 9 20 u16) (R.symmF u4); let u18 := R.transF1 (R.symm 9 20 u16) u1; let u19 := R.transF1 (R.symm 9 20 u16) u5; let u20 := of_f (fun u_h => c4191 a0 u17 u_h); let u21 := of_f (fun u_h => c4272 u19 u_h u18); let u22 := R.transF1 (R.symm 12 18 u20) u11; let u23 := R.transF2 u21 u7; let u24 := R.symm 13 1 (r4_2 hr3994 u8 u23 (R.symmF u9) (R.symmF u22) (R.symmF u0)); let u25 := R.transF1 (R.symm 1 13 u24) u6; let u26 := R.transF1 (R.symm 1 13 u24) (R.symmF u14); let u27 := R.transF2 (R.symm 1 13 u24) u13; let u28 := R.trans 1 13 8 u24 (R.symm 8 13 u21); let u29 := R.transF1 u21 u25; let u30 := R.transF1 u21 u26; let u31 := of_f (fun u_h => c4273 u30 u_h a0); let u32 := of_t (fun u_h => c4295 u_h u22 u27); let u33 := R.transF1 (R.symm 1 8 u28) (R.symmF u32); let u34 := of_f (fun u_h => c4236 u29 u_h u33); R.transC u34 u31 u2
  have c4297 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4003; let u1 := hm4044; let u2 := hm4045; let u3 := hm4062; let u4 := hm4081; let u5 := hm4097; let u6 := hm4100; let u7 := hm4106; let u8 := hm4109; let u9 := hm4124; let u10 := hm4137; let u11 := hm4148; let u12 := hm4149; let u13 := hm4162; let u14 := hm4167; let u15 := of_t (fun u_h => c4289 u_h); let u16 := of_f (fun u_h => c4293 u_h a0); let u17 := R.transF1 u16 u9; let u18 := of_f (fun u_h => c4296 u_h u17); let u19 := R.transF1 (R.symm 8 18 u18) u2; let u20 := R.transF1 (R.symm 8 18 u18) (R.symmF u1); let u21 := R.transF1 (R.symm 8 18 u18) u7; let u22 := R.transF1 (R.symm 8 18 u18) u0; let u23 := of_f (fun u_h => c4224 u19 u_h u22); let u24 := R.transF1 (R.symm 2 19 u23) u4; let u25 := R.symm 18 0 (r4_2 hr4107 u12 (R.symmF u21) (R.symmF u9) (R.symmF u24) (R.symmF u14)); let u26 := R.transF1 (R.symm 0 18 u25) (R.symmF u8); let u27 := of_f (fun u_h => c4239 u26 u_h u20); let u28 := R.transF1 (R.symm 1 20 u27) u8; let u29 := R.transF2 (R.symm 1 20 u27) (R.symmF u15); let u30 := R.transF1 (R.symm 1 20 u27) (R.symmF u10); let u31 := of_f (fun u_h => c4223 u28 u_h u30); let u32 := r4_4 hr4028 u13 u26 u29 u3 u12; let u33 := R.transF2 (R.symm 2 10 u31) (R.symmF u6); R.transC u23 (R.symm 3 19 u32) u33
  have c4307 : R.eq 1 18 = false → R.eq 12 18 = false → False := fun a0 a1 => let u0 := hm4005; let u1 := hm4044; let u2 := hm4045; let u3 := hm4062; let u4 := hm4097; let u5 := hm4100; let u6 := hm4109; let u7 := hm4137; let u8 := hm4148; let u9 := hm4149; let u10 := hm4151; let u11 := hm4162; let u12 := of_t (fun u_h => c4289 u_h); let u13 := of_f (fun u_h => c4297 u_h); let u14 := R.transF1 (R.symm 14 18 u13) u0; let u15 := R.transF1 (R.symm 14 18 u13) u10; let u16 := of_f (fun u_h => c4239 a0 u_h a1); let u17 := R.symm 12 3 (r4_1 hr4014 (R.symmF u8) a1 u11 a0 u3); let u18 := R.transF1 (R.symm 1 20 u16) u6; let u19 := R.transF2 (R.symm 1 20 u16) (R.symmF u12); let u20 := R.transF1 (R.symm 1 20 u16) (R.symmF u7); let u21 := R.transF2 (R.symm 3 12 u17) (R.symmF u1); let u22 := of_f (fun u_h => c4223 u18 u_h u20); let u23 := r4_4 hr4028 u11 a0 u19 u3 u9; let u24 := of_f (fun u_h => c4273 u21 u14 u_h); let u25 := R.transF2 (R.symm 2 10 u22) (R.symmF u5); let u26 := R.transF1 (R.symm 3 19 u23) u25; let u27 := of_f (fun u_h => c4224 u_h u26 u15); R.transC u27 (R.symm 8 18 u24) u2
  have c4308 : R.eq 1 18 = true → False := fun a0 => let u0 := hm4005; let u1 := hm4081; let u2 := hm4109; let u3 := hm4124; let u4 := hm4137; let u5 := hm4149; let u6 := hm4151; let u7 := hm4167; let u8 := of_f (fun u_h => c4297 u_h); let u9 := R.transF1 (R.symm 14 18 u8) u0; let u10 := R.transF1 (R.symm 14 18 u8) u6; let u11 := R.transF1 (R.symm 1 18 a0) u2; let u12 := R.transF1 (R.symm 1 18 a0) (R.symmF u4); let u13 := R.symm 19 0 (r4_4 hr4107 u5 (R.symmF u9) (R.symmF u11) (R.symmF u3) (R.symmF u7)); let u14 := of_f (fun u_h => c4224 u12 u_h u10); R.transC u13 (R.symm 2 19 u14) u1
  exact let u0 := hm4003; let u1 := hm4005; let u2 := hm4017; let u3 := hm4044; let u4 := hm4045; let u5 := hm4062; let u6 := hm4087; let u7 := hm4106; let u8 := hm4110; let u9 := hm4123; let u10 := hm4137; let u11 := hm4151; let u12 := hm4162; let u13 := of_f (fun u_h => c4297 u_h); let u14 := R.transF1 (R.symm 14 18 u13) u1; let u15 := R.transF1 (R.symm 14 18 u13) u11; let u16 := of_t (fun u_h => c4308 u_h); let u17 := of_f (fun u_h => c4307 u16 u_h); let u18 := R.transF1 u17 u5; let u19 := R.transF1 u17 u14; let u20 := R.transF1 (R.symm 12 18 u17) u3; let u21 := of_f (fun u_h => c4221 u_h u18 u19); let u22 := R.symm 17 7 (r4_4 hr3999 (R.symmF u9) (R.symmF u20) (R.symmF u15) (R.symmF u8) (R.symmF u0)); let u23 := R.transF1 u21 u4; let u24 := R.transF2 (R.symm 3 8 u21) (R.symmF u0); let u25 := R.transF1 u22 u2; hr4059 (R.symmF u6) (R.symmF u25) (R.symmF u24) (R.symmF u10) u23 u12

theorem bad24_46 : ¬ PathGood 2 4 (codeToTourney 7 262455) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 262455 c
  have hm4004 : R.eq 7 8 = false := R.symmF (hm2_of hnomono 2 4 1 rfl)
  have hm4039 : R.eq 4 18 = false := hm2_of hnomono 1 3 6 rfl
  have hm4042 : R.eq 4 7 = false := R.symmF (hm2_of hnomono 4 1 3 rfl)
  have hm4079 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4106 : R.eq 3 5 = false := R.symmF (hm2_of hnomono 2 3 0 rfl)
  have hm4124 : R.eq 2 5 = false := hm2_of hnomono 1 2 3 rfl
  have hm4074 : R.eq 0 2 = false := hm2_of hnomono 0 1 2 rfl
  have hm4100 : R.eq 0 3 = false := R.symmF (hm2_of hnomono 3 0 1 rfl)
  have hm4139 : R.eq 3 13 = false := R.symmF (hm2_of hnomono 5 3 0 rfl)
  have hm4033 : R.eq 1 6 = false := R.symmF (hm2_of hnomono 4 0 2 rfl)
  have hm4076 : R.eq 5 18 = false := hm2_of hnomono 2 3 6 rfl
  have hm4166 : R.eq 1 5 = false := hm2_of hnomono 0 2 3 rfl
  have hm4160 : R.eq 5 12 = false := R.symmF (hm2_of hnomono 5 2 3 rfl)
  have hm4043 : R.eq 8 12 = false := R.symmF (hm2_of hnomono 5 2 4 rfl)
  have hm4047 : R.eq 15 18 = false := R.symmF (hm2_of hnomono 3 6 0 rfl)
  have hm4152 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm4153 : R.eq 0 15 = false := R.symmF (hm2_of hnomono 6 0 1 rfl)
  have hm4001 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4015 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4150 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4026 : R.eq 8 9 = false := hm2_of hnomono 2 4 3 rfl
  have hm4044 : R.eq 2 8 = false := hm2_of hnomono 1 2 4 rfl
  have hm4167 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm3998 : R.eq 2 11 = false := R.symmF (hm2_of hnomono 5 1 2 rfl)
  have hm4060 : R.eq 11 20 = false := R.symmF (hm2_of hnomono 6 5 1 rfl)
  have hm4119 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4149 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4018 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4000 : R.eq 3 4 = false := R.symmF (hm2_of hnomono 1 3 0 rfl)
  have hm4005 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4032 : R.eq 1 8 = false := hm2_of hnomono 0 2 4 rfl
  have hm4097 : R.eq 6 8 = false := R.symmF (hm2_of hnomono 2 4 0 rfl)
  have hm4116 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4136 : R.eq 0 4 = false := hm2_of hnomono 0 1 3 rfl
  have hm4179 : R.eq 0 6 = false := R.symmF (hm2_of hnomono 4 0 1 rfl)
  have hm4019 : R.eq 1 15 = false := R.symmF (hm2_of hnomono 6 0 2 rfl)
  have hm4077 : R.eq 3 9 = false := R.symmF (hm2_of hnomono 4 3 0 rfl)
  have hm4132 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4171 : R.eq 1 3 = false := R.symmF (hm2_of hnomono 3 0 2 rfl)
  have hm4072 : R.eq 12 20 = false := R.symmF (hm2_of hnomono 6 5 2 rfl)
  have hm4099 : R.eq 4 11 = false := R.symmF (hm2_of hnomono 5 1 3 rfl)
  have hr4008 : R.eq 8 7 = false → R.eq 8 4 = false → R.eq 8 18 = false → R.eq 7 4 = false → R.eq 7 18 = false → R.eq 4 18 = false → False := hr4_of hnorain 2 4 1 3 6 rfl
  have hr4083 : R.eq 7 2 = false → R.eq 7 5 = false → R.eq 7 3 = false → R.eq 2 5 = false → R.eq 2 3 = false → R.eq 5 3 = false → False := hr4_of hnorain 4 1 2 3 0 rfl
  have hr4109 : R.eq 13 3 = false → R.eq 13 0 = false → R.eq 13 2 = false → R.eq 3 0 = false → R.eq 3 2 = false → R.eq 0 2 = false → False := hr4_of hnorain 5 3 0 1 2 rfl
  have hr4113 : R.eq 6 1 = false → R.eq 6 5 = false → R.eq 6 18 = false → R.eq 1 5 = false → R.eq 1 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 4 0 2 3 6 rfl
  have hr4115 : R.eq 12 5 = false → R.eq 12 3 = false → R.eq 12 0 = false → R.eq 5 3 = false → R.eq 5 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 5 2 3 0 1 rfl
  have hr4127 : R.eq 12 8 = false → R.eq 12 7 = false → R.eq 12 4 = false → R.eq 8 7 = false → R.eq 8 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 5 2 4 1 3 rfl
  have hr4129 : R.eq 9 18 = false → R.eq 9 15 = false → R.eq 9 0 = false → R.eq 18 15 = false → R.eq 18 0 = false → R.eq 15 0 = false → False := hr4_of hnorain 4 3 6 0 1 rfl
  have hr4134 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 6 5 4 1 rfl
  have hr4155 : R.eq 0 2 = false → R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 5 = false → R.eq 2 18 = false → R.eq 5 18 = false → False := hr4_of hnorain 0 1 2 3 6 rfl
  have hr4161 : R.eq 2 8 = false → R.eq 2 9 = false → R.eq 2 18 = false → R.eq 8 9 = false → R.eq 8 18 = false → R.eq 9 18 = false → False := hr4_of hnorain 1 2 4 3 6 rfl
  have hr4178 : R.eq 20 13 = false → R.eq 20 3 = false → R.eq 20 0 = false → R.eq 13 3 = false → R.eq 13 0 = false → R.eq 3 0 = false → False := hr4_of hnorain 6 5 3 0 1 rfl
  have hr4182 : R.eq 20 11 = false → R.eq 20 2 = false → R.eq 20 8 = false → R.eq 11 2 = false → R.eq 11 8 = false → R.eq 2 8 = false → False := hr4_of hnorain 6 5 1 2 4 rfl
  have hr4183 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 4 = false → R.eq 14 7 = false → R.eq 14 4 = false → R.eq 7 4 = false → False := hr4_of hnorain 6 5 4 1 3 rfl
  have hr4185 : R.eq 4 18 = false → R.eq 4 19 = false → R.eq 4 6 = false → R.eq 18 19 = false → R.eq 18 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 1 3 6 4 0 rfl
  have hr4186 : R.eq 19 7 = false → R.eq 19 2 = false → R.eq 19 5 = false → R.eq 7 2 = false → R.eq 7 5 = false → R.eq 2 5 = false → False := hr4_of hnorain 6 4 1 2 3 rfl
  have hr3993 : R.eq 6 0 = false → R.eq 6 4 = false → R.eq 6 18 = false → R.eq 0 4 = false → R.eq 0 18 = false → R.eq 4 18 = false → False := hr4_of hnorain 4 0 1 3 6 rfl
  have hr3992 : R.eq 19 9 = false → R.eq 19 3 = false → R.eq 19 1 = false → R.eq 9 3 = false → R.eq 9 1 = false → R.eq 3 1 = false → False := hr4_of hnorain 6 4 3 0 2 rfl
  have c4188 : R.eq 4 8 = false → R.eq 7 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4039; let u2 := hm4042; hr4008 (R.symmF u0) (R.symmF a0) a2 (R.symmF u2) a1 u1
  have c4221 : R.eq 2 3 = false → R.eq 3 7 = false → R.eq 5 7 = false → False := fun a0 a1 a2 => let u0 := hm4079; let u1 := hm4106; let u2 := hm4124; hr4083 (R.symmF u0) (R.symmF a2) (R.symmF a1) u2 a0 (R.symmF u1)
  have c4240 : R.eq 0 13 = false → R.eq 2 3 = false → R.eq 2 13 = false → False := fun a0 a1 a2 => let u0 := hm4074; let u1 := hm4100; let u2 := hm4139; hr4109 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u0
  have c4244 : R.eq 1 18 = false → R.eq 5 6 = false → R.eq 6 18 = false → False := fun a0 a1 a2 => let u0 := hm4033; let u1 := hm4076; let u2 := hm4166; hr4113 (R.symmF u0) (R.symmF a1) a2 u2 a0 u1
  have c4246 : R.eq 0 5 = false → R.eq 0 12 = false → R.eq 3 12 = false → False := fun a0 a1 a2 => let u0 := hm4100; let u1 := hm4106; let u2 := hm4160; hr4115 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4254 : R.eq 4 8 = false → R.eq 4 12 = false → R.eq 7 12 = false → False := fun a0 a1 a2 => let u0 := hm4004; let u1 := hm4042; let u2 := hm4043; hr4127 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u0) (R.symmF a0) (R.symmF u1)
  have c4256 : R.eq 0 9 = false → R.eq 0 18 = false → R.eq 9 15 = false → False := fun a0 a1 a2 => let u0 := hm4047; let u1 := hm4152; let u2 := hm4153; hr4129 u1 a2 (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4260 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4015; let u2 := hm4150; hr4134 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4274 : R.eq 0 5 = false → R.eq 0 18 = false → R.eq 2 18 = false → False := fun a0 a1 a2 => let u0 := hm4074; let u1 := hm4076; let u2 := hm4124; hr4155 u0 a0 a1 u2 a2 u1
  have c4279 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 8 18 = false → False := fun a0 a1 a2 => let u0 := hm4026; let u1 := hm4044; let u2 := hm4152; hr4161 u1 a0 a1 u0 a2 u2
  have c4293 : R.eq 0 13 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4100; let u1 := hm4139; let u2 := hm4167; hr4178 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4296 : R.eq 2 20 = false → R.eq 8 11 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm3998; let u1 := hm4044; let u2 := hm4060; hr4182 (R.symmF u2) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u1
  have c4297 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4042; let u2 := hm4150; hr4183 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4299 : R.eq 4 6 = false → R.eq 6 18 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4039; let u1 := hm4119; let u2 := hm4149; hr4185 u0 a2 a0 u2 (R.symmF a1) (R.symmF u1)
  have c4300 : R.eq 2 19 = false → R.eq 5 7 = false → R.eq 5 19 = false → False := fun a0 a1 a2 => let u0 := hm4018; let u1 := hm4079; let u2 := hm4124; hr4186 (R.symmF u0) (R.symmF a0) (R.symmF a2) (R.symmF u1) (R.symmF a1) u2
  have c4301 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4005; let u2 := hm4018; let u3 := hm4032; let u4 := hm4039; let u5 := hm4042; let u6 := hm4044; let u7 := hm4097; let u8 := hm4116; let u9 := hm4136; let u10 := hm4150; let u11 := hm4166; let u12 := hm4179; let u13 := R.transF1 (R.symm 14 18 a0) u1; let u14 := R.transF1 a0 u4; let u15 := R.transF1 (R.symm 14 18 a0) u10; let u16 := R.transF1 (R.symm 19 20 a1) u2; let u17 := of_f (fun u_h => c4297 u14 u_h u16); let u18 := R.transF1 (R.symm 4 20 u17) u9; let u19 := R.transF1 (R.symm 4 20 u17) u0; let u20 := of_f (fun u_h => c4293 u_h u18 u19); let u21 := R.transF2 (R.symm 0 13 u20) u8; let u22 := R.symm 6 4 (r4_1 hr3993 (R.symmF u12) u13 u9 u21 u4); let u23 := R.transF2 (R.symm 4 6 u22) u7; let u24 := of_f (fun u_h => c4188 u23 u15 u_h); let u25 := R.transF1 (R.symm 8 18 u24) u3; let u26 := R.transF1 (R.symm 8 18 u24) u6; let u27 := of_f (fun u_h => c4244 u25 u_h u13); let u28 := of_f (fun u_h => c4274 u_h u21 u26); R.transC u28 u27 u12
  have c4302 : R.eq 19 20 = true → False := fun a0 => let u0 := hm4004; let u1 := hm4018; let u2 := hm4019; let u3 := hm4074; let u4 := hm4076; let u5 := hm4077; let u6 := hm4079; let u7 := hm4100; let u8 := hm4106; let u9 := hm4124; let u10 := hm4132; let u11 := hm4150; let u12 := hm4152; let u13 := hm4153; let u14 := hm4166; let u15 := hm4171; let u16 := of_t (fun u_h => c4301 u_h a0); let u17 := R.transF1 (R.symm 19 20 a0) u1; let u18 := of_f (fun u_h => c4260 u_h u17 u16); let u19 := R.transF1 (R.symm 7 18 u18) u6; let u20 := R.transF1 u18 u4; let u21 := R.transF1 (R.symm 7 18 u18) (R.symmF u0); let u22 := of_f (fun u_h => c4279 u_h u19 u21); let u23 := R.transF1 (R.symm 2 9 u22) u3; let u24 := R.transF2 (R.symm 2 9 u22) u10; let u25 := R.transF2 (R.symm 2 9 u22) (R.symmF u5); let u26 := of_f (fun u_h => c4300 u24 u20 u_h); let u27 := of_f (fun u_h => c4221 u25 u_h u20); let u28 := R.transF1 (R.symm 5 19 u26) u14; let u29 := R.transF1 (R.symm 5 19 u26) u8; let u30 := R.trans 3 7 18 u27 u18; let u31 := R.symm 9 1 (r4_4 hr3992 (R.symmF u10) (R.symmF u29) (R.symmF u28) (R.symmF u5) (R.symmF u15)); let u32 := R.transF1 (R.symm 3 18 u30) u7; let u33 := R.transF2 u31 u2; c4256 u23 u32 u33
  have c4303 : R.eq 7 20 = false → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 _ a2 => let u0 := hm4004; let u1 := hm4019; let u2 := hm4074; let u3 := hm4076; let u4 := hm4077; let u5 := hm4079; let u6 := hm4100; let u7 := hm4106; let u8 := hm4124; let u9 := hm4132; let u10 := hm4150; let u11 := hm4152; let u12 := hm4153; let u13 := hm4166; let u14 := hm4171; let u15 := of_f (fun u_h => c4260 u_h a0 a2); let u16 := R.transF1 (R.symm 7 18 u15) u5; let u17 := R.transF1 u15 u3; let u18 := R.transF1 (R.symm 7 18 u15) (R.symmF u0); let u19 := of_f (fun u_h => c4279 u_h u16 u18); let u20 := R.transF1 (R.symm 2 9 u19) u2; let u21 := R.transF2 (R.symm 2 9 u19) u9; let u22 := R.transF2 (R.symm 2 9 u19) (R.symmF u4); let u23 := of_f (fun u_h => c4300 u21 u17 u_h); let u24 := R.transF1 (R.symm 5 19 u23) u13; let u25 := of_f (fun u_h => c4221 u22 u_h u17); let u26 := R.transF1 (R.symm 5 19 u23) u7; let u27 := R.symm 9 1 (r4_4 hr3992 (R.symmF u9) (R.symmF u26) (R.symmF u24) (R.symmF u4) (R.symmF u14)); let u28 := R.transF2 u27 u1; let u29 := of_f (fun u_h => c4256 u20 u_h u28); let u30 := R.trans 3 7 18 u25 u15; R.transC u29 (R.symm 3 18 u30) u6
  have c4304 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4000; let u1 := hm4004; let u2 := hm4015; let u3 := hm4032; let u4 := hm4039; let u5 := hm4042; let u6 := hm4072; let u7 := hm4079; let u8 := hm4097; let u9 := hm4099; let u10 := hm4136; let u11 := hm4160; let u12 := hm4166; let u13 := hm4179; let u14 := of_f (fun u_h => c4303 u_h a0 a1); let u15 := R.transF2 (R.symm 7 20 u14) (R.symmF u2); let u16 := R.transF1 (R.symm 7 20 u14) u7; let u17 := R.transF2 (R.symm 7 20 u14) (R.symmF u6); let u18 := R.transF1 (R.symm 7 20 u14) (R.symmF u1); let u19 := of_f (fun u_h => c4296 u16 u_h u18); let u20 := R.transF1 u19 u9; let u21 := of_f (fun u_h => c4254 u20 u_h u17); let u22 := of_f (fun u_h => c4188 u20 u15 u_h); let u23 := R.transF1 (R.symm 4 12 u21) u10; let u24 := R.transF1 (R.symm 4 12 u21) u0; let u25 := R.transF1 (R.symm 8 18 u22) u3; let u26 := R.transF1 (R.symm 8 18 u22) u8; let u27 := of_f (fun u_h => c4246 u_h u23 u24); let u28 := of_f (fun u_h => c4244 u25 u_h u26); R.transC u27 u28 u13
  have c4305 : R.eq 7 20 = true → R.eq 14 18 = false → False := fun a0 _ => let u0 := hm4000; let u1 := hm4004; let u2 := hm4015; let u3 := hm4032; let u4 := hm4039; let u5 := hm4042; let u6 := hm4072; let u7 := hm4079; let u8 := hm4097; let u9 := hm4099; let u10 := hm4136; let u11 := hm4160; let u12 := hm4166; let u13 := hm4179; let u14 := R.transF1 (R.symm 7 20 a0) u7; let u15 := R.transF2 (R.symm 7 20 a0) (R.symmF u6); let u16 := R.transF1 (R.symm 7 20 a0) (R.symmF u1); let u17 := of_f (fun u_h => c4296 u14 u_h u16); let u18 := R.transF1 u17 u9; let u19 := of_f (fun u_h => c4254 u18 u_h u15); let u20 := R.transF1 (R.symm 4 12 u19) u10; let u21 := R.transF1 (R.symm 4 12 u19) u0; let u22 := of_f (fun u_h => c4246 u_h u20 u21); let u23 := R.transF2 u22 u13; let u24 := R.transF2 (R.symm 7 20 a0) (R.symmF u2); let u25 := of_f (fun u_h => c4188 u18 u24 u_h); let u26 := R.transF1 (R.symm 8 18 u25) u3; let u27 := of_f (fun u_h => c4244 u26 u23 u_h); R.transC u27 (R.symm 8 18 u25) u8
  have c4306 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4004; let u1 := hm4019; let u2 := hm4074; let u3 := hm4076; let u4 := hm4077; let u5 := hm4079; let u6 := hm4116; let u7 := hm4132; let u8 := hm4139; let u9 := hm4150; let u10 := hm4152; let u11 := hm4153; let u12 := hm4166; let u13 := hm4171; let u14 := of_f (fun u_h => c4304 u_h a0); let u15 := of_t (fun u_h => c4305 u_h a0); let u16 := R.transF1 (R.symm 13 19 u14) u8; let u17 := R.transF1 u14 u7; let u18 := of_f (fun u_h => c4260 u_h u15 a0); let u19 := R.transF1 (R.symm 7 18 u18) u5; let u20 := R.transF1 u18 u3; let u21 := R.transF1 (R.symm 7 18 u18) (R.symmF u0); let u22 := of_f (fun u_h => c4279 u_h u19 u21); let u23 := R.transF1 (R.symm 2 9 u22) u2; let u24 := R.transF2 (R.symm 2 9 u22) u7; let u25 := R.transF2 (R.symm 2 9 u22) (R.symmF u4); let u26 := R.transF2 (R.symm 2 9 u22) u17; let u27 := of_f (fun u_h => c4300 u24 u20 u_h); let u28 := of_f (fun u_h => c4240 u_h u25 u26); let u29 := R.transF2 (R.symm 0 13 u28) u6; let u30 := R.transF1 (R.symm 5 19 u27) u12; let u31 := of_f (fun u_h => c4256 u23 u29 u_h); let u32 := R.symm 9 1 (r4_4 hr3992 (R.symmF u7) (R.symmF u16) (R.symmF u30) (R.symmF u4) (R.symmF u13)); R.transC u32 u31 u1
  have c4316 : R.eq 4 20 = true → False := fun a0 => let u0 := hm4000; let u1 := hm4005; let u2 := hm4032; let u3 := hm4039; let u4 := hm4042; let u5 := hm4044; let u6 := hm4097; let u7 := hm4116; let u8 := hm4136; let u9 := hm4150; let u10 := hm4166; let u11 := hm4179; let u12 := of_t (fun u_h => c4302 u_h); let u13 := of_f (fun u_h => c4306 u_h); let u14 := R.transF1 (R.symm 14 18 u13) u1; let u15 := R.transF1 (R.symm 14 18 u13) u9; let u16 := R.transF1 (R.symm 4 20 a0) u8; let u17 := R.transF2 (R.symm 4 20 a0) (R.symmF u12); let u18 := R.transF1 (R.symm 4 20 a0) u0; let u19 := of_f (fun u_h => c4293 u_h u16 u18); let u20 := of_f (fun u_h => c4299 u_h u14 u17); let u21 := R.transF2 (R.symm 0 13 u19) u7; let u22 := R.transF2 (R.symm 4 6 u20) u6; let u23 := of_f (fun u_h => c4188 u22 u15 u_h); let u24 := R.transF1 (R.symm 8 18 u23) u2; let u25 := of_f (fun u_h => c4244 u24 u_h u14); let u26 := R.transF1 u25 u11; let u27 := R.transF1 (R.symm 8 18 u23) u5; c4274 u26 u21 u27
  exact let u0 := hm4000; let u1 := hm4004; let u2 := hm4005; let u3 := hm4032; let u4 := hm4039; let u5 := hm4042; let u6 := hm4072; let u7 := hm4079; let u8 := hm4099; let u9 := hm4136; let u10 := hm4150; let u11 := hm4160; let u12 := hm4166; let u13 := hm4179; let u14 := of_f (fun u_h => c4306 u_h); let u15 := R.transF1 (R.symm 14 18 u14) u2; let u16 := R.transF1 u14 u4; let u17 := R.transF1 (R.symm 14 18 u14) u10; let u18 := of_t (fun u_h => c4316 u_h); let u19 := of_f (fun u_h => c4297 u16 u18 u_h); let u20 := R.transF1 (R.symm 7 20 u19) u7; let u21 := R.transF2 (R.symm 7 20 u19) (R.symmF u6); let u22 := R.transF1 (R.symm 7 20 u19) (R.symmF u1); let u23 := of_f (fun u_h => c4296 u20 u_h u22); let u24 := R.transF1 u23 u8; let u25 := of_f (fun u_h => c4188 u24 u17 u_h); let u26 := of_f (fun u_h => c4254 u24 u_h u21); let u27 := R.transF1 (R.symm 8 18 u25) u3; let u28 := R.transF1 (R.symm 4 12 u26) u9; let u29 := R.transF1 (R.symm 4 12 u26) u0; let u30 := of_f (fun u_h => c4244 u27 u_h u15); let u31 := of_f (fun u_h => c4246 u_h u28 u29); R.transC u31 u30 u13

theorem bad24_47 : ¬ PathGood 2 4 (codeToTourney 7 266252) := by
  rintro ⟨_, c, hnomono, hnorain⟩
  let R := mkEqRel 7 266252 c
  have hm4021 : R.eq 18 20 = false := hm2_of hnomono 3 6 5 rfl
  have hm4065 : R.eq 3 18 = false := hm2_of hnomono 0 3 6 rfl
  have hm4113 : R.eq 0 3 = false := hm2_of hnomono 1 0 3 rfl
  have hm4008 : R.eq 6 14 = false := R.symmF (hm2_of hnomono 5 4 0 rfl)
  have hm4040 : R.eq 3 6 = false := R.symmF (hm2_of hnomono 4 0 3 rfl)
  have hm4096 : R.eq 12 14 = false := hm2_of hnomono 2 5 4 rfl
  have hm4010 : R.eq 0 7 = false := R.symmF (hm2_of hnomono 4 1 0 rfl)
  have hm4024 : R.eq 7 19 = false := R.symmF (hm2_of hnomono 6 4 1 rfl)
  have hm4017 : R.eq 2 4 = false := R.symmF (hm2_of hnomono 3 1 2 rfl)
  have hm4062 : R.eq 4 9 = false := R.symmF (hm2_of hnomono 4 3 1 rfl)
  have hm4140 : R.eq 9 19 = false := R.symmF (hm2_of hnomono 6 4 3 rfl)
  have hm4001 : R.eq 14 20 = false := R.symmF (hm2_of hnomono 6 5 4 rfl)
  have hm4042 : R.eq 1 8 = false := R.symmF (hm2_of hnomono 4 2 0 rfl)
  have hm4079 : R.eq 8 14 = false := R.symmF (hm2_of hnomono 5 4 2 rfl)
  have hm4048 : R.eq 8 12 = false := hm2_of hnomono 4 2 5 rfl
  have hm4112 : R.eq 12 13 = false := hm2_of hnomono 2 5 3 rfl
  have hm4124 : R.eq 13 18 = false := hm2_of hnomono 5 3 6 rfl
  have hm4075 : R.eq 9 14 = false := R.symmF (hm2_of hnomono 5 4 3 rfl)
  have hm4066 : R.eq 2 16 = false := R.symmF (hm2_of hnomono 6 1 2 rfl)
  have hm4086 : R.eq 16 18 = false := R.symmF (hm2_of hnomono 3 6 1 rfl)
  have hm4158 : R.eq 9 18 = false := hm2_of hnomono 4 3 6 rfl
  have hm3999 : R.eq 3 4 = false := hm2_of hnomono 0 3 1 rfl
  have hm4002 : R.eq 10 20 = false := R.symmF (hm2_of hnomono 6 5 0 rfl)
  have hm4105 : R.eq 3 10 = false := R.symmF (hm2_of hnomono 5 0 3 rfl)
  have hm4156 : R.eq 7 14 = false := R.symmF (hm2_of hnomono 5 4 1 rfl)
  have hm4145 : R.eq 8 19 = false := R.symmF (hm2_of hnomono 6 4 2 rfl)
  have hm4153 : R.eq 18 19 = false := hm2_of hnomono 3 6 4 rfl
  have hm4101 : R.eq 5 9 = false := R.symmF (hm2_of hnomono 4 3 2 rfl)
  have hm4163 : R.eq 5 12 = false := hm2_of hnomono 3 2 5 rfl
  have hm4126 : R.eq 6 19 = false := R.symmF (hm2_of hnomono 6 4 0 rfl)
  have hm4127 : R.eq 4 13 = false := R.symmF (hm2_of hnomono 5 3 1 rfl)
  have hm4144 : R.eq 0 4 = false := R.symmF (hm2_of hnomono 3 1 0 rfl)
  have hm4168 : R.eq 13 20 = false := R.symmF (hm2_of hnomono 6 5 3 rfl)
  have hm4020 : R.eq 1 17 = false := R.symmF (hm2_of hnomono 6 2 0 rfl)
  have hm4125 : R.eq 17 18 = false := R.symmF (hm2_of hnomono 3 6 2 rfl)
  have hm4129 : R.eq 12 17 = false := R.symmF (hm2_of hnomono 6 2 5 rfl)
  have hm4170 : R.eq 1 3 = false := hm2_of hnomono 2 0 3 rfl
  have hm4084 : R.eq 2 7 = false := R.symmF (hm2_of hnomono 4 1 2 rfl)
  have hm4116 : R.eq 2 12 = false := hm2_of hnomono 1 2 5 rfl
  have hm4178 : R.eq 10 12 = false := R.symmF (hm2_of hnomono 2 5 0 rfl)
  have hm4184 : R.eq 0 16 = false := R.symmF (hm2_of hnomono 6 1 0 rfl)
  have hm4016 : R.eq 5 13 = false := R.symmF (hm2_of hnomono 5 3 2 rfl)
  have hr4030 : R.eq 0 3 = false → R.eq 0 18 = false → R.eq 0 20 = false → R.eq 3 18 = false → R.eq 3 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 1 0 3 6 5 rfl
  have hr4044 : R.eq 12 14 = false → R.eq 12 6 = false → R.eq 12 3 = false → R.eq 14 6 = false → R.eq 14 3 = false → R.eq 6 3 = false → False := hr4_of hnorain 2 5 4 0 3 rfl
  have hr4056 : R.eq 19 7 = false → R.eq 19 0 = false → R.eq 19 3 = false → R.eq 7 0 = false → R.eq 7 3 = false → R.eq 0 3 = false → False := hr4_of hnorain 6 4 1 0 3 rfl
  have hr4061 : R.eq 19 9 = false → R.eq 19 4 = false → R.eq 19 2 = false → R.eq 9 4 = false → R.eq 9 2 = false → R.eq 4 2 = false → False := hr4_of hnorain 6 4 3 1 2 rfl
  have hr4073 : R.eq 6 3 = false → R.eq 6 18 = false → R.eq 6 20 = false → R.eq 3 18 = false → R.eq 3 20 = false → R.eq 18 20 = false → False := hr4_of hnorain 4 0 3 6 5 rfl
  have hr4078 : R.eq 20 14 = false → R.eq 20 8 = false → R.eq 20 1 = false → R.eq 14 8 = false → R.eq 14 1 = false → R.eq 8 1 = false → False := hr4_of hnorain 6 5 4 2 0 rfl
  have hr4083 : R.eq 8 12 = false → R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 13 = false → R.eq 12 18 = false → R.eq 13 18 = false → False := hr4_of hnorain 4 2 5 3 6 rfl
  have hr4090 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 8 = false → R.eq 20 14 = false → R.eq 20 8 = false → R.eq 14 8 = false → False := hr4_of hnorain 3 6 5 4 2 rfl
  have hr4093 : R.eq 20 14 = false → R.eq 20 9 = false → R.eq 20 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 6 5 4 3 1 rfl
  have hr4094 : R.eq 12 14 = false → R.eq 12 9 = false → R.eq 12 4 = false → R.eq 14 9 = false → R.eq 14 4 = false → R.eq 9 4 = false → False := hr4_of hnorain 2 5 4 3 1 rfl
  have hr4108 : R.eq 9 18 = false → R.eq 9 16 = false → R.eq 9 2 = false → R.eq 18 16 = false → R.eq 18 2 = false → R.eq 16 2 = false → False := hr4_of hnorain 4 3 6 1 2 rfl
  have hr4130 : R.eq 20 10 = false → R.eq 20 3 = false → R.eq 20 4 = false → R.eq 10 3 = false → R.eq 10 4 = false → R.eq 3 4 = false → False := hr4_of hnorain 6 5 0 3 1 rfl
  have hr4142 : R.eq 18 20 = false → R.eq 18 14 = false → R.eq 18 7 = false → R.eq 20 14 = false → R.eq 20 7 = false → R.eq 14 7 = false → False := hr4_of hnorain 3 6 5 4 1 rfl
  have hr4063 : R.eq 12 13 = false → R.eq 12 18 = false → R.eq 12 19 = false → R.eq 13 18 = false → R.eq 13 19 = false → R.eq 18 19 = false → False := hr4_of hnorain 2 5 3 6 4 rfl
  have hr3995 : R.eq 3 18 = false → R.eq 3 20 = false → R.eq 3 14 = false → R.eq 18 20 = false → R.eq 18 14 = false → R.eq 20 14 = false → False := hr4_of hnorain 0 3 6 5 4 rfl
  have hr4165 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 7 = false → R.eq 18 19 = false → R.eq 18 7 = false → R.eq 19 7 = false → False := hr4_of hnorain 5 3 6 4 1 rfl
  have hr4173 : R.eq 19 9 = false → R.eq 19 5 = false → R.eq 19 12 = false → R.eq 9 5 = false → R.eq 9 12 = false → R.eq 5 12 = false → False := hr4_of hnorain 6 4 3 2 5 rfl
  have hr4180 : R.eq 13 18 = false → R.eq 13 19 = false → R.eq 13 6 = false → R.eq 18 19 = false → R.eq 18 6 = false → R.eq 19 6 = false → False := hr4_of hnorain 5 3 6 4 0 rfl
  have hr4183 : R.eq 20 14 = false → R.eq 20 7 = false → R.eq 20 0 = false → R.eq 14 7 = false → R.eq 14 0 = false → R.eq 7 0 = false → False := hr4_of hnorain 6 5 4 1 0 rfl
  have hr4103 : R.eq 20 13 = false → R.eq 20 4 = false → R.eq 20 0 = false → R.eq 13 4 = false → R.eq 13 0 = false → R.eq 4 0 = false → False := hr4_of hnorain 6 5 3 1 0 rfl
  have hr4033 : R.eq 18 17 = false → R.eq 18 12 = false → R.eq 18 14 = false → R.eq 17 12 = false → R.eq 17 14 = false → R.eq 12 14 = false → False := hr4_of hnorain 3 6 2 5 4 rfl
  have hr4023 : R.eq 8 12 = false → R.eq 8 13 = false → R.eq 8 4 = false → R.eq 12 13 = false → R.eq 12 4 = false → R.eq 13 4 = false → False := hr4_of hnorain 4 2 5 3 1 rfl
  have c4187 : R.eq 0 18 = false → R.eq 0 20 = false → R.eq 3 20 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4065; let u2 := hm4113; hr4030 u2 a0 a1 u1 a2 u0
  have c4193 : R.eq 3 12 = false → R.eq 3 14 = false → R.eq 6 12 = false → False := fun a0 a1 a2 => let u0 := hm4008; let u1 := hm4040; let u2 := hm4096; hr4044 u2 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u1)
  have c4199 : R.eq 0 19 = false → R.eq 3 7 = false → R.eq 3 19 = false → False := fun a0 a1 a2 => let u0 := hm4010; let u1 := hm4024; let u2 := hm4113; hr4056 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) (R.symmF a1) u2
  have c4202 : R.eq 2 9 = false → R.eq 2 19 = false → R.eq 4 19 = false → False := fun a0 a1 a2 => let u0 := hm4017; let u1 := hm4062; let u2 := hm4140; hr4061 (R.symmF u2) (R.symmF a2) (R.symmF a1) (R.symmF u1) (R.symmF a0) (R.symmF u0)
  have c4206 : R.eq 3 20 = false → R.eq 6 18 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4021; let u1 := hm4040; let u2 := hm4065; hr4073 (R.symmF u1) a1 a2 u2 a0 u0
  have c4210 : R.eq 1 14 = false → R.eq 1 20 = false → R.eq 8 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4042; let u2 := hm4079; hr4078 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4213 : R.eq 8 13 = false → R.eq 8 18 = false → R.eq 12 18 = false → False := fun a0 a1 a2 => let u0 := hm4048; let u1 := hm4112; let u2 := hm4124; hr4083 u0 a0 a1 u1 a2 u2
  have c4218 : R.eq 8 18 = false → R.eq 8 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4021; let u2 := hm4079; hr4090 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4220 : R.eq 4 14 = false → R.eq 4 20 = false → R.eq 9 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4062; let u2 := hm4075; hr4093 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4221 : R.eq 4 12 = false → R.eq 4 14 = false → R.eq 9 12 = false → False := fun a0 a1 a2 => let u0 := hm4062; let u1 := hm4075; let u2 := hm4096; hr4094 u2 (R.symmF a2) (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4229 : R.eq 2 9 = false → R.eq 2 18 = false → R.eq 9 16 = false → False := fun a0 a1 a2 => let u0 := hm4066; let u1 := hm4086; let u2 := hm4158; hr4108 u2 a2 (R.symmF a0) (R.symmF u1) (R.symmF a1) (R.symmF u0)
  have c4240 : R.eq 3 20 = false → R.eq 4 10 = false → R.eq 4 20 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4002; let u2 := hm4105; hr4130 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u2) (R.symmF a1) u0
  have c4250 : R.eq 7 18 = false → R.eq 7 20 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4021; let u2 := hm4156; hr4142 u1 (R.symmF a2) (R.symmF a0) (R.symmF u0) (R.symmF a1) (R.symmF u2)
  have c4259 : R.eq 8 18 = false → R.eq 12 18 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4112; let u1 := hm4124; let u2 := hm4145; let u3 := hm4153; let u4 := of_f (fun u_h => c4213 u_h a0 a1); let u5 := R.transF2 u4 u2; hr4063 u0 a1 a2 u1 u5 u3
  have c4262 : R.eq 3 14 = false → R.eq 3 20 = false → R.eq 6 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4008; let u2 := hm4021; let u3 := hm4065; let u4 := R.symm 18 14 (r4_4 hr3995 u3 a1 a0 u2 (R.symmF u0)); let u5 := R.transF1 (R.symm 14 18 u4) u1; c4206 a1 u5 a2
  have c4267 : R.eq 7 13 = false → R.eq 7 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4024; let u1 := hm4124; let u2 := hm4153; hr4165 u1 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u0)
  have c4272 : R.eq 5 19 = false → R.eq 9 12 = false → R.eq 12 19 = false → False := fun a0 a1 a2 => let u0 := hm4101; let u1 := hm4140; let u2 := hm4163; hr4173 (R.symmF u1) (R.symmF a0) (R.symmF a2) (R.symmF u0) a1 u2
  have c4278 : R.eq 6 13 = false → R.eq 6 18 = false → R.eq 13 19 = false → False := fun a0 a1 a2 => let u0 := hm4124; let u1 := hm4126; let u2 := hm4153; hr4180 u0 a2 (R.symmF a0) u2 (R.symmF a1) (R.symmF u1)
  have c4281 : R.eq 0 14 = false → R.eq 0 20 = false → R.eq 7 20 = false → False := fun a0 a1 a2 => let u0 := hm4001; let u1 := hm4010; let u2 := hm4156; hr4183 (R.symmF u0) (R.symmF a2) (R.symmF a1) (R.symmF u2) (R.symmF a0) (R.symmF u1)
  have c4282 : R.eq 14 18 = true → R.eq 19 20 = true → False := fun a0 a1 => let u0 := hm3999; let u1 := hm4008; let u2 := hm4024; let u3 := hm4065; let u4 := hm4079; let u5 := hm4096; let u6 := hm4112; let u7 := hm4113; let u8 := hm4124; let u9 := hm4127; let u10 := hm4144; let u11 := hm4145; let u12 := hm4168; let u13 := R.transF1 a0 u3; let u14 := R.transF1 (R.symm 14 18 a0) u1; let u15 := R.transF1 (R.symm 14 18 a0) u5; let u16 := R.transF1 (R.symm 14 18 a0) u4; let u17 := R.transF1 (R.symm 19 20 a1) u2; let u18 := of_f (fun u_h => c4213 u_h u16 u15); let u19 := R.transF2 u18 u11; let u20 := of_f (fun u_h => c4278 u_h u14 u19); let u21 := R.transF2 (R.symm 6 13 u20) u12; let u22 := of_f (fun u_h => c4262 u13 u_h u21); let u23 := R.transF1 (R.symm 3 20 u22) u7; let u24 := R.transF1 (R.symm 3 20 u22) (R.symmF u0); let u25 := R.symm 13 0 (r4_4 hr4103 (R.symmF u12) (R.symmF u24) (R.symmF u23) (R.symmF u9) (R.symmF u10)); let u26 := R.transF1 a0 u8; let u27 := of_f (fun u_h => c4281 u_h u23 u17); R.transC (R.symm 0 13 u25) u27 u26
  have c4283 : R.eq 19 20 = true → False := fun a0 => let u0 := hm3999; let u1 := hm4001; let u2 := hm4010; let u3 := hm4020; let u4 := hm4021; let u5 := hm4024; let u6 := hm4048; let u7 := hm4065; let u8 := hm4079; let u9 := hm4096; let u10 := hm4113; let u11 := hm4125; let u12 := hm4129; let u13 := hm4140; let u14 := hm4144; let u15 := hm4145; let u16 := hm4156; let u17 := hm4170; let u18 := of_t (fun u_h => c4282 u_h a0); let u19 := R.transF1 (R.symm 19 20 a0) u13; let u20 := R.transF1 (R.symm 19 20 a0) u15; let u21 := R.transF1 (R.symm 19 20 a0) u5; let u22 := of_f (fun u_h => c4250 u_h u21 u18); let u23 := R.transF1 (R.symm 7 18 u22) u2; let u24 := of_f (fun u_h => c4218 u_h u20 u18); let u25 := R.transF1 (R.symm 8 18 u24) (R.symmF u6); let u26 := R.symm 17 14 (r4_4 hr4033 (R.symmF u11) (R.symmF u25) (R.symmF u18) (R.symmF u12) u9); let u27 := R.transF1 u26 u3; let u28 := of_f (fun u_h => c4210 u27 u_h u20); let u29 := R.transF1 (R.symm 1 20 u28) (R.symmF u17); let u30 := of_f (fun u_h => c4187 u23 u_h u29); let u31 := r4_2 hr3995 u7 u29 u4 (R.symmF u18) (R.symmF u1); let u32 := R.transF1 (R.symm 0 20 u30) (R.symmF u14); let u33 := R.transF1 (R.symm 3 14 u31) (R.symmF u0); c4220 u33 u32 u19
  have c4284 : R.eq 3 20 = true → R.eq 3 7 = false → R.eq 4 20 = false → R.eq 13 19 = false → False := fun a0 a1 a2 a3 => let u0 := hm4113; let u1 := hm4127; let u2 := hm4144; let u3 := hm4168; let u4 := of_t (fun u_h => c4283 u_h); let u5 := R.transF1 (R.symm 3 20 a0) u0; let u6 := R.transF2 (R.symm 3 20 a0) (R.symmF u4); let u7 := R.symm 13 0 (r4_4 hr4103 (R.symmF u3) (R.symmF a2) (R.symmF u5) (R.symmF u1) (R.symmF u2)); let u8 := of_f (fun u_h => c4199 u_h a1 u6); R.transC (R.symm 0 13 u7) u8 a3
  have c4285 : R.eq 4 20 = false → R.eq 7 18 = true → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 a3 => let u0 := hm3999; let u1 := hm4001; let u2 := hm4010; let u3 := hm4021; let u4 := hm4065; let u5 := hm4084; let u6 := hm4096; let u7 := hm4113; let u8 := hm4116; let u9 := hm4158; let u10 := hm4178; let u11 := hm4184; let u12 := R.transF1 (R.symm 7 18 a1) u2; let u13 := R.transF1 a1 u4; let u14 := R.transF1 (R.symm 7 18 a1) u5; let u15 := of_t (fun u_h => c4284 u_h u13 a0 a2); let u16 := of_f (fun u_h => c4187 u12 u_h u15); let u17 := of_f (fun u_h => c4240 u15 u_h a0); let u18 := r4_2 hr3995 u4 u15 u3 (R.symmF a3) (R.symmF u1); let u19 := R.transF2 (R.symm 4 10 u17) u10; let u20 := R.transF1 (R.symm 3 14 u18) (R.symmF u0); let u21 := of_f (fun u_h => c4220 u20 a0 u_h); let u22 := R.trans 0 20 9 u16 (R.symm 9 20 u21); let u23 := R.transF2 u22 u11; let u24 := of_f (fun u_h => c4229 u_h u14 u23); let u25 := R.transF2 u24 u8; c4221 u19 u20 u25
  have c4286 : R.eq 7 18 = true → R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 a2 => let u0 := hm3999; let u1 := hm4010; let u2 := hm4065; let u3 := hm4113; let u4 := hm4144; let u5 := R.transF1 (R.symm 7 18 a0) u1; let u6 := of_f (fun u_h => c4285 u_h a0 a1 a2); let u7 := R.transF1 (R.symm 4 20 u6) u4; let u8 := of_f (fun u_h => c4187 u5 u7 u_h); R.transC u8 (R.symm 4 20 u6) u0
  have c4287 : R.eq 13 19 = false → R.eq 14 18 = false → False := fun a0 a1 => let u0 := hm4156; let u1 := hm4168; let u2 := of_t (fun u_h => c4286 u_h a0 a1); let u3 := of_f (fun u_h => c4267 u_h u2 a0); let u4 := of_f (fun u_h => c4250 u2 u_h a1); R.transC (R.symm 7 13 u3) u4 u1
  have c4288 : R.eq 14 18 = false → False := fun a0 => let u0 := hm4016; let u1 := hm4020; let u2 := hm4021; let u3 := hm4048; let u4 := hm4062; let u5 := hm4065; let u6 := hm4079; let u7 := hm4096; let u8 := hm4112; let u9 := hm4113; let u10 := hm4116; let u11 := hm4124; let u12 := hm4125; let u13 := hm4127; let u14 := hm4129; let u15 := hm4140; let u16 := hm4144; let u17 := hm4145; let u18 := hm4153; let u19 := hm4158; let u20 := hm4170; let u21 := hm4184; let u22 := of_f (fun u_h => c4287 u_h a0); let u23 := R.transF1 u22 u17; let u24 := R.transF1 (R.symm 13 19 u22) u8; let u25 := R.transF1 (R.symm 13 19 u22) u0; let u26 := R.transF1 (R.symm 13 19 u22) u13; let u27 := of_f (fun u_h => c4272 u25 u_h u24); let u28 := R.transF2 u27 u19; let u29 := of_f (fun u_h => c4213 u23 u_h u28); let u30 := R.transF1 u27 u10; let u31 := R.transF1 (R.symm 9 12 u27) u4; let u32 := R.symm 17 14 (r4_4 hr4033 (R.symmF u12) (R.symmF u28) (R.symmF a0) (R.symmF u14) u7); let u33 := R.transF2 (R.symm 8 18 u29) u2; let u34 := of_f (fun u_h => c4202 u30 u_h u26); let u35 := R.symm 8 4 (r4_2 hr4023 u3 u23 u8 (R.symmF u31) (R.symmF u13)); let u36 := R.transF1 u32 u1; let u37 := R.transF2 (R.symm 2 19 u34) (R.symmF u18); let u38 := R.transF1 (R.symm 4 8 u35) u16; let u39 := R.transF2 (R.symm 4 8 u35) u33; let u40 := R.transF2 (R.symm 4 8 u35) u6; let u41 := of_f (fun u_h => c4210 u36 u_h u33); let u42 := of_f (fun u_h => c4229 u30 u37 u_h); let u43 := R.transF1 (R.symm 8 18 u29) u38; let u44 := of_f (fun u_h => c4220 u40 u39 u_h); let u45 := R.transF1 (R.symm 1 20 u41) (R.symmF u20); let u46 := R.transF1 u42 u21; let u47 := of_f (fun u_h => c4187 u43 u_h u45); R.transC u47 (R.symm 9 20 u44) u46
  exact let u0 := hm4008; let u1 := hm4065; let u2 := hm4079; let u3 := hm4096; let u4 := hm4112; let u5 := hm4124; let u6 := hm4126; let u7 := hm4145; let u8 := hm4168; let u9 := of_t (fun u_h => c4283 u_h); let u10 := of_f (fun u_h => c4288 u_h); let u11 := R.transF1 u10 u1; let u12 := R.transF1 (R.symm 14 18 u10) u0; let u13 := R.transF1 (R.symm 14 18 u10) u3; let u14 := R.transF1 (R.symm 14 18 u10) u2; let u15 := of_f (fun u_h => c4213 u_h u14 u13); let u16 := of_f (fun u_h => c4259 u14 u13 u_h); let u17 := R.transF2 u15 u7; let u18 := R.transF2 (R.symm 12 19 u16) u9; let u19 := R.transF1 u16 u6; let u20 := of_f (fun u_h => c4278 u_h u12 u17); let u21 := of_f (fun u_h => c4193 u_h u11 u19); let u22 := R.transF2 (R.symm 6 13 u20) u8; let u23 := R.transF2 (R.symm 3 12 u21) u18; c4262 u11 u23 u22

end TournamentEdgeColor.MaxLean
