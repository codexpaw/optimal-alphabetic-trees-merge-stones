import KaryAlphabetic.V6.Feasible
import KaryAlphabetic.V6.Optimal
import KaryAlphabetic.V6.Low
import KaryAlphabetic.V6.High
namespace KaryAlphabetic.V6

def ratio (W x : Nat) := if x = 0 then 1 else W/x

def pruned : Policy where
  useUp := fun _ W x _ m _ => decide (m ≤ ratio W x)
  useDown := fun k W x _ m _ => decide (ratio W x ≤ k*m+2*(k-1))

theorem pruning_ok : Adequate pruned := by
  intro w k a b p l m r hk ha hb hp hz hl hr hf
  let W := rangeSum w a (b-a)
  let R := ratio W (w p)
  have huv : m ≤ k*m+2*(k-1) := by
    have := Nat.mul_le_mul_right m hk
    omega
  by_cases hi : R < m
  · refine .inr ⟨decide_eq_true (show R ≤ k*m+2*(k-1) by omega),?_⟩
    by_cases h : w p = 0
    · have hr' : R = 1 := by simp [R,ratio,h]
      have he := hz h
      subst p
      exact zeros_down hk hb hp h (by omega) hf
    · have h' : W / w p < m := by simpa [R,ratio,h] using hi
      exact skip_up hk ha hb hp ((Nat.div_lt_iff_lt_mul (by omega)).mp h') hf
  · have hu : pruned.useUp k W (w p) l m r = true := decide_eq_true (show m ≤ R by omega)
    by_cases lo : k*m+2*(k-1) < R
    · have h : w p ≠ 0 := by
        intro h
        have hr' : R = 1 := by simp [R,ratio,h]
        omega
      have hW : k*m+l+r < W / w p := by
        have hr' : R = W / w p := by simp [R,ratio,h]
        omega
      have hmul := Nat.mul_lt_mul_of_pos_right hW (by omega : 0 < w p)
      exact .inl ⟨hu,force_up hk ha hb hp (Nat.lt_of_lt_of_le hmul (Nat.div_mul_le_self _ _)) hf⟩
    · obtain ⟨c,ht,rfl⟩ := (cartesian_dp_exact w k a b p l m r (by omega) ha hb hp hf).2
      rcases ht with h|h
      · exact .inl ⟨hu,h⟩
      · exact .inr ⟨decide_eq_true (show R ≤ k*m+2*(k-1) by omega),h⟩

def solve (xs : List Nat) (k : Nat) := run pruned xs k

theorem solve_correct (xs : List Nat) (k : Nat) (hk : 3 ≤ k) (c : Nat) :
    solve xs k = some c ↔ Best xs k c :=
  run_correct pruning_ok xs k hk c

theorem solve_none (xs : List Nat) (k : Nat) (hk : 3 ≤ k) :
    solve xs k = none ↔ ¬ ∃ t, Realizes xs k t :=
  run_none pruning_ok xs k hk

theorem solve_length (xs : List Nat) (k : Nat) (hk : 3 ≤ k) :
    solve xs k = none ↔ xs.length % (k-1) ≠ 1 :=
  run_length pruning_ok xs k hk

theorem pruning_equivalent (xs : List Nat) (k : Nat) (hk : 3 ≤ k) :
    solve xs k = run allMoves xs k := by
  cases h : solve xs k with
  | none => exact ((run_none all_ok xs k hk).mpr ((solve_none xs k hk).mp h)).symm
  | some c => exact ((run_correct all_ok xs k hk c).mpr ((solve_correct xs k hk c).mp h)).symm

end KaryAlphabetic.V6
