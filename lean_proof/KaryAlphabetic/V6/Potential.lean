/-!
A finite integer potential for the ratio jumps in V6. We prove estimates
independently of any real logarithm. t is the number of available powers of two.
The algorithm and its complete asymptotic analysis are not encoded here.
-/
namespace KaryPotential

def pot : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => pot t x + min x (2^t)

theorem mono (t x y : Nat) (h : x ≤ y) : pot t x ≤ pot t y := by
  induction t with
  | zero => simpa [pot]
  | succ t ih =>
    rw [pot, pot]
    omega

theorem subadd (t x y : Nat) : pot t (x+y) ≤ pot t x + pot t y := by
  induction t with
  | zero => simp [pot]
  | succ t ih =>
    rw [pot, pot, pot]
    have h1 := Nat.min_le_right (x+y) (2^t)
    have h2 := Nat.min_le_left (x+y) (2^t)
    by_cases hx : x ≤ 2^t
    · rw [Nat.min_eq_left hx]
      by_cases hy : y ≤ 2^t
      · rw [Nat.min_eq_left hy]
        omega
      · rw [Nat.min_eq_right (by omega : 2^t ≤ y)]
        omega
    · rw [Nat.min_eq_right (by omega : 2^t ≤ x)]
      have hz := Nat.zero_le (min y (2^t))
      omega

theorem scaled (t x c : Nat) : pot t (c*x) ≤ c*pot t x := by
  induction c with
  | zero =>
    simp only [Nat.zero_mul]
    induction t with
    | zero => simp [pot]
    | succ t ih =>
      rw [pot]
      omega
  | succ c ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    have hs := subadd t (c*x) x
    omega

/-- Doubling pays at least x, because the extra terms are monotone. -/
theorem growth (t x : Nat) : pot t x + x ≤ pot t (2*x) := by
  induction t with
  | zero => simp [pot]; omega
  | succ t ih =>
    rw [pot,pot]
    omega

theorem upper (t x : Nat) : pot t x ≤ x + 2^t := by
  induction t with
  | zero => simp [pot]
  | succ t ih =>
    rw [pot, Nat.pow_succ]
    omega

/-- The loss in doubling is bounded by a constant times x. -/
theorem near_double (t x : Nat) : 2 * pot t x ≤ pot t (2*x) + 4*x := by
  induction t with
  | zero => simp [pot]
  | succ t ih =>
    by_cases hs : 2*x ≤ 2^t
    · rw [pot,pot]
      omega
    · have hu := upper (t+1) x
      rw [Nat.pow_succ] at hu
      have hg := growth (t+1) x
      omega

theorem charge_rise (t x y : Nat) (h : 2*x ≤ y) :
    pot t x ≤ 5 * (pot t y - pot t x) := by
  have := mono t _ _ h
  have := growth t x
  have := near_double t x
  omega

theorem pay_drop (t x y d : Nat) (h : x ≤ y+d) :
    pot t x - pot t y ≤ pot t d := by
  have h1 := mono t _ _ h
  have h2 := subadd t y d
  omega

/-- Total of all positive rises in potential on a chain ending at zero. -/
def rises (t : Nat) : Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | x, (_,y)::tail => (pot t y - pot t x) + rises t y tail

def paid (t : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d,_)::tail => pot t d + paid t tail

def valid : Nat → List (Nat × Nat) → Prop
  | x, [] => x = 0
  | x, (d,y)::tail => x ≤ y+d ∧ valid y tail

theorem telescoping (t : Nat) (edges : List (Nat × Nat)) :
    ∀ x, valid x edges → pot t x + rises t x edges ≤ paid t edges := by
  induction edges with
  | nil =>
    intro x h
    have hx : x = 0 := h
    subst x
    have hh := scaled t 0 0
    simp only [Nat.zero_mul] at hh
    rw [rises,paid,Nat.add_zero]
    exact hh
  | cons p tail ih =>
    obtain ⟨d,y⟩ := p
    intro x h
    rw [valid] at h
    have hx := pay_drop t x y d h.1
    have hy := ih y h.2
    rw [paid,rises]
    omega

#print axioms subadd
#print axioms scaled
#print axioms charge_rise
#print axioms pay_drop
#print axioms telescoping
end KaryPotential
