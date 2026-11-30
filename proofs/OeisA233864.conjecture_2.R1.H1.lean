import FormalConjectures.OEIS.«233864»
import OMAReductions.R_OeisA233864_conjecture_2_R1

/-!
# `OeisA233864.conjecture_2.R1.H1`: the finite range `0 < n ≤ 400`

Step `H1` of reduction `OeisA233864.conjecture_2.R1`: for every `0 < n ≤ 400` there is
`0 < k < 2n` with `2n + σ(k)` prime.  For each `n` the proof exhibits an explicit `k`,
lets the kernel evaluate `σ(k)` (`decide` on a closed numeral identity), and closes the
primality of the resulting numeral with `norm_num`.  No axioms beyond Mathlib's are used.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.R_OeisA233864_conjecture_2_R1

/-- The step statement, for one integer. -/
def Good (n : ℕ) : Prop := ∃ k, 0 < k ∧ k < 2 * n ∧ Nat.Prime (2 * n + σ 1 k)

theorem good_1 : Good 1 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_2 : Good 2 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_3 : Good 3 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_4 : Good 4 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_5 : Good 5 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_6 : Good 6 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_7 : Good 7 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_8 : Good 8 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_9 : Good 9 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_10 : Good 10 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_11 : Good 11 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_12 : Good 12 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_13 : Good 13 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_14 : Good 14 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_15 : Good 15 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_16 : Good 16 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_17 : Good 17 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_18 : Good 18 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_19 : Good 19 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_20 : Good 20 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_21 : Good 21 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_22 : Good 22 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_23 : Good 23 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_24 : Good 24 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_25 : Good 25 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_26 : Good 26 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_27 : Good 27 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_28 : Good 28 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_29 : Good 29 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_30 : Good 30 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_31 : Good 31 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_32 : Good 32 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_33 : Good 33 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_34 : Good 34 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_35 : Good 35 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_36 : Good 36 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_37 : Good 37 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_38 : Good 38 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_39 : Good 39 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_40 : Good 40 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_41 : Good 41 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_42 : Good 42 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_43 : Good 43 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_44 : Good 44 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_45 : Good 45 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_46 : Good 46 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_47 : Good 47 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_48 : Good 48 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_49 : Good 49 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_50 : Good 50 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_51 : Good 51 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_52 : Good 52 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_53 : Good 53 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_54 : Good 54 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_55 : Good 55 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_56 : Good 56 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_57 : Good 57 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_58 : Good 58 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_59 : Good 59 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_60 : Good 60 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_61 : Good 61 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_62 : Good 62 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_63 : Good 63 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_64 : Good 64 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_65 : Good 65 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_66 : Good 66 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_67 : Good 67 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_68 : Good 68 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_69 : Good 69 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_70 : Good 70 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_71 : Good 71 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_72 : Good 72 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_73 : Good 73 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_74 : Good 74 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_75 : Good 75 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_76 : Good 76 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_77 : Good 77 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_78 : Good 78 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_79 : Good 79 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_80 : Good 80 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_81 : Good 81 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_82 : Good 82 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_83 : Good 83 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_84 : Good 84 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_85 : Good 85 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_86 : Good 86 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_87 : Good 87 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_88 : Good 88 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_89 : Good 89 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_90 : Good 90 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_91 : Good 91 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_92 : Good 92 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_93 : Good 93 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_94 : Good 94 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_95 : Good 95 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_96 : Good 96 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_97 : Good 97 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_98 : Good 98 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_99 : Good 99 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_100 : Good 100 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_101 : Good 101 := by
  refine ⟨16, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 16 = 31 := by decide
  rw [hσ]
  norm_num

theorem good_102 : Good 102 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_103 : Good 103 := by
  refine ⟨32, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 32 = 63 := by decide
  rw [hσ]
  norm_num

theorem good_104 : Good 104 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_105 : Good 105 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_106 : Good 106 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_107 : Good 107 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_108 : Good 108 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_109 : Good 109 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_110 : Good 110 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_111 : Good 111 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_112 : Good 112 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_113 : Good 113 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_114 : Good 114 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_115 : Good 115 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_116 : Good 116 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_117 : Good 117 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_118 : Good 118 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_119 : Good 119 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_120 : Good 120 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_121 : Good 121 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_122 : Good 122 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_123 : Good 123 := by
  refine ⟨16, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 16 = 31 := by decide
  rw [hσ]
  norm_num

theorem good_124 : Good 124 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_125 : Good 125 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_126 : Good 126 := by
  refine ⟨16, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 16 = 31 := by decide
  rw [hσ]
  norm_num

theorem good_127 : Good 127 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_128 : Good 128 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_129 : Good 129 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_130 : Good 130 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_131 : Good 131 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_132 : Good 132 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_133 : Good 133 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_134 : Good 134 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_135 : Good 135 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_136 : Good 136 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_137 : Good 137 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_138 : Good 138 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_139 : Good 139 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_140 : Good 140 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_141 : Good 141 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_142 : Good 142 := by
  refine ⟨32, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 32 = 63 := by decide
  rw [hσ]
  norm_num

theorem good_143 : Good 143 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_144 : Good 144 := by
  refine ⟨36, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 36 = 91 := by decide
  rw [hσ]
  norm_num

theorem good_145 : Good 145 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_146 : Good 146 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_147 : Good 147 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_148 : Good 148 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_149 : Good 149 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_150 : Good 150 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_151 : Good 151 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_152 : Good 152 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_153 : Good 153 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_154 : Good 154 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_155 : Good 155 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_156 : Good 156 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_157 : Good 157 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_158 : Good 158 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_159 : Good 159 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_160 : Good 160 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_161 : Good 161 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_162 : Good 162 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_163 : Good 163 := by
  refine ⟨32, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 32 = 63 := by decide
  rw [hσ]
  norm_num

theorem good_164 : Good 164 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_165 : Good 165 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_166 : Good 166 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_167 : Good 167 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_168 : Good 168 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_169 : Good 169 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_170 : Good 170 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_171 : Good 171 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_172 : Good 172 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_173 : Good 173 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_174 : Good 174 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_175 : Good 175 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_176 : Good 176 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_177 : Good 177 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_178 : Good 178 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_179 : Good 179 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_180 : Good 180 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_181 : Good 181 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_182 : Good 182 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_183 : Good 183 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_184 : Good 184 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_185 : Good 185 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_186 : Good 186 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_187 : Good 187 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_188 : Good 188 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_189 : Good 189 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_190 : Good 190 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_191 : Good 191 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_192 : Good 192 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_193 : Good 193 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_194 : Good 194 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_195 : Good 195 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_196 : Good 196 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_197 : Good 197 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_198 : Good 198 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_199 : Good 199 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_200 : Good 200 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_201 : Good 201 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_202 : Good 202 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_203 : Good 203 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_204 : Good 204 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_205 : Good 205 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_206 : Good 206 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_207 : Good 207 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_208 : Good 208 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_209 : Good 209 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_210 : Good 210 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_211 : Good 211 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_212 : Good 212 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_213 : Good 213 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_214 : Good 214 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_215 : Good 215 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_216 : Good 216 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_217 : Good 217 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_218 : Good 218 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_219 : Good 219 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_220 : Good 220 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_221 : Good 221 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_222 : Good 222 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_223 : Good 223 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_224 : Good 224 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_225 : Good 225 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_226 : Good 226 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_227 : Good 227 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_228 : Good 228 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_229 : Good 229 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_230 : Good 230 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_231 : Good 231 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_232 : Good 232 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_233 : Good 233 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_234 : Good 234 := by
  refine ⟨16, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 16 = 31 := by decide
  rw [hσ]
  norm_num

theorem good_235 : Good 235 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_236 : Good 236 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_237 : Good 237 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_238 : Good 238 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_239 : Good 239 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_240 : Good 240 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_241 : Good 241 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_242 : Good 242 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_243 : Good 243 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_244 : Good 244 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_245 : Good 245 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_246 : Good 246 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_247 : Good 247 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_248 : Good 248 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_249 : Good 249 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_250 : Good 250 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_251 : Good 251 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_252 : Good 252 := by
  refine ⟨64, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 64 = 127 := by decide
  rw [hσ]
  norm_num

theorem good_253 : Good 253 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_254 : Good 254 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_255 : Good 255 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_256 : Good 256 := by
  refine ⟨49, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 49 = 57 := by decide
  rw [hσ]
  norm_num

theorem good_257 : Good 257 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_258 : Good 258 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_259 : Good 259 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_260 : Good 260 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_261 : Good 261 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_262 : Good 262 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_263 : Good 263 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_264 : Good 264 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_265 : Good 265 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_266 : Good 266 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_267 : Good 267 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_268 : Good 268 := by
  refine ⟨32, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 32 = 63 := by decide
  rw [hσ]
  norm_num

theorem good_269 : Good 269 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_270 : Good 270 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_271 : Good 271 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_272 : Good 272 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_273 : Good 273 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_274 : Good 274 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_275 : Good 275 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_276 : Good 276 := by
  refine ⟨36, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 36 = 91 := by decide
  rw [hσ]
  norm_num

theorem good_277 : Good 277 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_278 : Good 278 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_279 : Good 279 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_280 : Good 280 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_281 : Good 281 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_282 : Good 282 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_283 : Good 283 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_284 : Good 284 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_285 : Good 285 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_286 : Good 286 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_287 : Good 287 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_288 : Good 288 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_289 : Good 289 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_290 : Good 290 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_291 : Good 291 := by
  refine ⟨16, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 16 = 31 := by decide
  rw [hσ]
  norm_num

theorem good_292 : Good 292 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_293 : Good 293 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_294 : Good 294 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_295 : Good 295 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_296 : Good 296 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_297 : Good 297 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_298 : Good 298 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_299 : Good 299 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_300 : Good 300 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_301 : Good 301 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_302 : Good 302 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_303 : Good 303 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_304 : Good 304 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_305 : Good 305 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_306 : Good 306 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_307 : Good 307 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_308 : Good 308 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_309 : Good 309 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_310 : Good 310 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_311 : Good 311 := by
  refine ⟨16, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 16 = 31 := by decide
  rw [hσ]
  norm_num

theorem good_312 : Good 312 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_313 : Good 313 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_314 : Good 314 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_315 : Good 315 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_316 : Good 316 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_317 : Good 317 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_318 : Good 318 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_319 : Good 319 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_320 : Good 320 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_321 : Good 321 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_322 : Good 322 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_323 : Good 323 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_324 : Good 324 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_325 : Good 325 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_326 : Good 326 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_327 : Good 327 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_328 : Good 328 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_329 : Good 329 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_330 : Good 330 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_331 : Good 331 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_332 : Good 332 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_333 : Good 333 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_334 : Good 334 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_335 : Good 335 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_336 : Good 336 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_337 : Good 337 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_338 : Good 338 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_339 : Good 339 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_340 : Good 340 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_341 : Good 341 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_342 : Good 342 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_343 : Good 343 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_344 : Good 344 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_345 : Good 345 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_346 : Good 346 := by
  refine ⟨72, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 72 = 195 := by decide
  rw [hσ]
  norm_num

theorem good_347 : Good 347 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_348 : Good 348 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_349 : Good 349 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_350 : Good 350 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_351 : Good 351 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_352 : Good 352 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_353 : Good 353 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_354 : Good 354 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_355 : Good 355 := by
  refine ⟨32, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 32 = 63 := by decide
  rw [hσ]
  norm_num

theorem good_356 : Good 356 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_357 : Good 357 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_358 : Good 358 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_359 : Good 359 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_360 : Good 360 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_361 : Good 361 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_362 : Good 362 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_363 : Good 363 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_364 : Good 364 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_365 : Good 365 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_366 : Good 366 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_367 : Good 367 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_368 : Good 368 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_369 : Good 369 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_370 : Good 370 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_371 : Good 371 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_372 : Good 372 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_373 : Good 373 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_374 : Good 374 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_375 : Good 375 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_376 : Good 376 := by
  refine ⟨49, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 49 = 57 := by decide
  rw [hσ]
  norm_num

theorem good_377 : Good 377 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_378 : Good 378 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_379 : Good 379 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_380 : Good 380 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_381 : Good 381 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_382 : Good 382 := by
  refine ⟨32, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 32 = 63 := by decide
  rw [hσ]
  norm_num

theorem good_383 : Good 383 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_384 : Good 384 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_385 : Good 385 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_386 : Good 386 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_387 : Good 387 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_388 : Good 388 := by
  refine ⟨32, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 32 = 63 := by decide
  rw [hσ]
  norm_num

theorem good_389 : Good 389 := by
  refine ⟨16, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 16 = 31 := by decide
  rw [hσ]
  norm_num

theorem good_390 : Good 390 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_391 : Good 391 := by
  refine ⟨8, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 8 = 15 := by decide
  rw [hσ]
  norm_num

theorem good_392 : Good 392 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_393 : Good 393 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_394 : Good 394 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem good_395 : Good 395 := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 4 = 7 := by decide
  rw [hσ]
  norm_num

theorem good_396 : Good 396 := by
  refine ⟨16, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 16 = 31 := by decide
  rw [hσ]
  norm_num

theorem good_397 : Good 397 := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 2 = 3 := by decide
  rw [hσ]
  norm_num

theorem good_398 : Good 398 := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 1 = 1 := by decide
  rw [hσ]
  norm_num

theorem good_399 : Good 399 := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 9 = 13 := by decide
  rw [hσ]
  norm_num

theorem good_400 : Good 400 := by
  refine ⟨18, by norm_num, by norm_num, ?_⟩
  have hσ : σ 1 18 = 39 := by decide
  rw [hσ]
  norm_num

theorem witness : ∀ n : ℕ, 0 < n → n ≤ 400 → Good n := by
  intro n h1 h2
  interval_cases n
  · exact good_1
  · exact good_2
  · exact good_3
  · exact good_4
  · exact good_5
  · exact good_6
  · exact good_7
  · exact good_8
  · exact good_9
  · exact good_10
  · exact good_11
  · exact good_12
  · exact good_13
  · exact good_14
  · exact good_15
  · exact good_16
  · exact good_17
  · exact good_18
  · exact good_19
  · exact good_20
  · exact good_21
  · exact good_22
  · exact good_23
  · exact good_24
  · exact good_25
  · exact good_26
  · exact good_27
  · exact good_28
  · exact good_29
  · exact good_30
  · exact good_31
  · exact good_32
  · exact good_33
  · exact good_34
  · exact good_35
  · exact good_36
  · exact good_37
  · exact good_38
  · exact good_39
  · exact good_40
  · exact good_41
  · exact good_42
  · exact good_43
  · exact good_44
  · exact good_45
  · exact good_46
  · exact good_47
  · exact good_48
  · exact good_49
  · exact good_50
  · exact good_51
  · exact good_52
  · exact good_53
  · exact good_54
  · exact good_55
  · exact good_56
  · exact good_57
  · exact good_58
  · exact good_59
  · exact good_60
  · exact good_61
  · exact good_62
  · exact good_63
  · exact good_64
  · exact good_65
  · exact good_66
  · exact good_67
  · exact good_68
  · exact good_69
  · exact good_70
  · exact good_71
  · exact good_72
  · exact good_73
  · exact good_74
  · exact good_75
  · exact good_76
  · exact good_77
  · exact good_78
  · exact good_79
  · exact good_80
  · exact good_81
  · exact good_82
  · exact good_83
  · exact good_84
  · exact good_85
  · exact good_86
  · exact good_87
  · exact good_88
  · exact good_89
  · exact good_90
  · exact good_91
  · exact good_92
  · exact good_93
  · exact good_94
  · exact good_95
  · exact good_96
  · exact good_97
  · exact good_98
  · exact good_99
  · exact good_100
  · exact good_101
  · exact good_102
  · exact good_103
  · exact good_104
  · exact good_105
  · exact good_106
  · exact good_107
  · exact good_108
  · exact good_109
  · exact good_110
  · exact good_111
  · exact good_112
  · exact good_113
  · exact good_114
  · exact good_115
  · exact good_116
  · exact good_117
  · exact good_118
  · exact good_119
  · exact good_120
  · exact good_121
  · exact good_122
  · exact good_123
  · exact good_124
  · exact good_125
  · exact good_126
  · exact good_127
  · exact good_128
  · exact good_129
  · exact good_130
  · exact good_131
  · exact good_132
  · exact good_133
  · exact good_134
  · exact good_135
  · exact good_136
  · exact good_137
  · exact good_138
  · exact good_139
  · exact good_140
  · exact good_141
  · exact good_142
  · exact good_143
  · exact good_144
  · exact good_145
  · exact good_146
  · exact good_147
  · exact good_148
  · exact good_149
  · exact good_150
  · exact good_151
  · exact good_152
  · exact good_153
  · exact good_154
  · exact good_155
  · exact good_156
  · exact good_157
  · exact good_158
  · exact good_159
  · exact good_160
  · exact good_161
  · exact good_162
  · exact good_163
  · exact good_164
  · exact good_165
  · exact good_166
  · exact good_167
  · exact good_168
  · exact good_169
  · exact good_170
  · exact good_171
  · exact good_172
  · exact good_173
  · exact good_174
  · exact good_175
  · exact good_176
  · exact good_177
  · exact good_178
  · exact good_179
  · exact good_180
  · exact good_181
  · exact good_182
  · exact good_183
  · exact good_184
  · exact good_185
  · exact good_186
  · exact good_187
  · exact good_188
  · exact good_189
  · exact good_190
  · exact good_191
  · exact good_192
  · exact good_193
  · exact good_194
  · exact good_195
  · exact good_196
  · exact good_197
  · exact good_198
  · exact good_199
  · exact good_200
  · exact good_201
  · exact good_202
  · exact good_203
  · exact good_204
  · exact good_205
  · exact good_206
  · exact good_207
  · exact good_208
  · exact good_209
  · exact good_210
  · exact good_211
  · exact good_212
  · exact good_213
  · exact good_214
  · exact good_215
  · exact good_216
  · exact good_217
  · exact good_218
  · exact good_219
  · exact good_220
  · exact good_221
  · exact good_222
  · exact good_223
  · exact good_224
  · exact good_225
  · exact good_226
  · exact good_227
  · exact good_228
  · exact good_229
  · exact good_230
  · exact good_231
  · exact good_232
  · exact good_233
  · exact good_234
  · exact good_235
  · exact good_236
  · exact good_237
  · exact good_238
  · exact good_239
  · exact good_240
  · exact good_241
  · exact good_242
  · exact good_243
  · exact good_244
  · exact good_245
  · exact good_246
  · exact good_247
  · exact good_248
  · exact good_249
  · exact good_250
  · exact good_251
  · exact good_252
  · exact good_253
  · exact good_254
  · exact good_255
  · exact good_256
  · exact good_257
  · exact good_258
  · exact good_259
  · exact good_260
  · exact good_261
  · exact good_262
  · exact good_263
  · exact good_264
  · exact good_265
  · exact good_266
  · exact good_267
  · exact good_268
  · exact good_269
  · exact good_270
  · exact good_271
  · exact good_272
  · exact good_273
  · exact good_274
  · exact good_275
  · exact good_276
  · exact good_277
  · exact good_278
  · exact good_279
  · exact good_280
  · exact good_281
  · exact good_282
  · exact good_283
  · exact good_284
  · exact good_285
  · exact good_286
  · exact good_287
  · exact good_288
  · exact good_289
  · exact good_290
  · exact good_291
  · exact good_292
  · exact good_293
  · exact good_294
  · exact good_295
  · exact good_296
  · exact good_297
  · exact good_298
  · exact good_299
  · exact good_300
  · exact good_301
  · exact good_302
  · exact good_303
  · exact good_304
  · exact good_305
  · exact good_306
  · exact good_307
  · exact good_308
  · exact good_309
  · exact good_310
  · exact good_311
  · exact good_312
  · exact good_313
  · exact good_314
  · exact good_315
  · exact good_316
  · exact good_317
  · exact good_318
  · exact good_319
  · exact good_320
  · exact good_321
  · exact good_322
  · exact good_323
  · exact good_324
  · exact good_325
  · exact good_326
  · exact good_327
  · exact good_328
  · exact good_329
  · exact good_330
  · exact good_331
  · exact good_332
  · exact good_333
  · exact good_334
  · exact good_335
  · exact good_336
  · exact good_337
  · exact good_338
  · exact good_339
  · exact good_340
  · exact good_341
  · exact good_342
  · exact good_343
  · exact good_344
  · exact good_345
  · exact good_346
  · exact good_347
  · exact good_348
  · exact good_349
  · exact good_350
  · exact good_351
  · exact good_352
  · exact good_353
  · exact good_354
  · exact good_355
  · exact good_356
  · exact good_357
  · exact good_358
  · exact good_359
  · exact good_360
  · exact good_361
  · exact good_362
  · exact good_363
  · exact good_364
  · exact good_365
  · exact good_366
  · exact good_367
  · exact good_368
  · exact good_369
  · exact good_370
  · exact good_371
  · exact good_372
  · exact good_373
  · exact good_374
  · exact good_375
  · exact good_376
  · exact good_377
  · exact good_378
  · exact good_379
  · exact good_380
  · exact good_381
  · exact good_382
  · exact good_383
  · exact good_384
  · exact good_385
  · exact good_386
  · exact good_387
  · exact good_388
  · exact good_389
  · exact good_390
  · exact good_391
  · exact good_392
  · exact good_393
  · exact good_394
  · exact good_395
  · exact good_396
  · exact good_397
  · exact good_398
  · exact good_399
  · exact good_400

end OMA.R_OeisA233864_conjecture_2_R1

/-- `OMA.solution`: step `H1` of reduction `OeisA233864.conjecture_2.R1`. -/
theorem OMA.solution : OMA.R_OeisA233864_conjecture_2_R1.H1 :=
  OMA.R_OeisA233864_conjecture_2_R1.witness
