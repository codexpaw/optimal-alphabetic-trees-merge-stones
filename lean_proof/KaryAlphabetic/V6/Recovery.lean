import KaryAlphabetic.V6.Curve
import KaryAlphabetic.V6.Witness

namespace KaryAlphabetic.V6
variable {w : Nat → Nat} {k a b A B D P e S M l m r c : Nat} {T : Table}

def Prefix (w : Nat → Nat) (k a b M : Nat) (T : Table) :=
  ∀ l m r, l < k → r < k → m ≤ M → m ≤ b-a → Cell w k a b l m r (T l m r)

/-- Pair all compatible path offsets and terminal rows. The condition on the
multiplier includes the additional terminal-space cutoff used by V6. -/
def Point (w : Nat → Nat) (k a b A B D e S M l r : Nat) (T : Table) (y z : Nat) : Prop :=
  ∃ u v Q off c x d, Route w k A B a b D l r u v Q off c ∧
    u < k ∧ v < k ∧ Q ≤ k^e ∧ Q*(S-D) ≤ x ∧ x ≤ M ∧ x ≤ B-A ∧
    ((Q*y : Nat):Int) + off = (x:Int) ∧ T u x v = some d ∧ z = c+d

theorem point_sound (hk : 3 ≤ k) (hs : 2*D+2 < S) (ht : Prefix w k A B M T)
    (h : Point w k a b A B D e S M l r T m c) :
    HasForest w k a b l m r ∧ optForest w k a b l m r ≤ c := by
  obtain ⟨u,v,Q,off,z,x,d,hpath,hu,hv,_,hlo,hhi,hsize,hgrid,hd,rfl⟩ := h
  obtain ⟨hf,rfl⟩ := (ht _ _ _ hu hv hhi hsize _).mp hd
  obtain ⟨hQ,_,hoff⟩ := hpath.bounds hk
  have hm : D < m := by
    have h1 : (Q:Int)*((S:Int)-D) ≤ (x:Int) := by
      rw [← Int.ofNat_sub (by omega : D ≤ S),← Int.natCast_mul]
      omega
    rw [Int.natCast_mul] at hgrid
    have := KaryBatch.safe_row S D Q x off m (by omega) (by omega) h1 (by omega) hgrid
    omega
  exact block_shortcut_safe_sound (hpath.safe hk hm) x hgrid hf

theorem Route.is_pow {u v Q : Nat} {off : Int}
    (h : Route w k A B a b D l r u v Q off c) : ∃ j, Q = k ^ j := by
  induction h with
  | stop => exact ⟨0, by simp⟩
  | cut _ _ _ _ _ _ ih => exact ih
  | up _ _ _ _ _ ih =>
    obtain ⟨j, rfl⟩ := ih
    exact ⟨j + 1, by rw [Nat.pow_succ']⟩

/-- A smaller exponent suffices when the next multiplier cannot fit a terminal row. -/
def Fits (k E e gap room : Nat) : Prop :=
  E = e ∨ room < k ^ (e + 1) * gap

theorem Fits.trim {E j gap room : Nat} (h : Fits k E e gap room) (hk : 3 ≤ k)
    (hQ : k^j ≤ k^E) (hx : k^j * gap ≤ room) : k^j ≤ k^e := by
  rcases h with rfl | hlt
  · exact hQ
  by_cases hj : j ≤ e
  · exact Nat.pow_le_pow_right (by omega) hj
  have hle : k^(e+1) ≤ k^j := Nat.pow_le_pow_right (by omega) (by omega)
  exact absurd (Nat.le_trans (Nat.mul_le_mul_right gap hle) hx) (Nat.not_le.mpr hlt)

structure Window (w : Nat → Nat) (k a b A B D P e S M : Nat) (T : Table) : Prop where
  arity : 3 ≤ k
  chain : Spine w P A B a b D
  margin : 2*D+2 < S
  budget : ∃ E, P < k^E*(S-D) ∧ Fits k E e (S-D) (min (B-A) M)
  capacity : min (b-a) (cap k D P) ≤ M
  terminal : Prefix w k A B M T

theorem point_tight (h : Window w k a b A B D P e S M T)
    (hl : l < k) (hr : r < k) (hs : S ≤ m) (hm : m ≤ M)
    (hf : HasForest w k a b l m r) :
    Point w k a b A B D e S M l r T m (optForest w k a b l m r) := by
  have hs' := h.margin
  obtain ⟨E,hbudget,hfit⟩ := h.budget
  have hp := Nat.lt_of_lt_of_le hbudget (Nat.mul_le_mul_left (k^E) (Nat.sub_le_sub_right hs D))
  obtain ⟨u,v,Q,off,z,x,route,hu,hv,hQ,hx,hgrid,hbot,hh⟩ :=
    route_exists h.arity h.chain hl hr (by omega) hp hf
  have hsize := (root_bounds (Nat.le_trans (by decide) h.arity) hbot).1
  have he := h.chain.size
  have hc := h.capacity
  unfold cap at hc
  have hm' : x ≤ M := by omega
  have hlo : Q*(S-D) ≤ x := by
    have hbound := (route.bounds h.arity).2.1
    have hmul := Nat.mul_le_mul_left Q hs
    rw [Nat.mul_sub]
    omega
  obtain ⟨j,rfl⟩ := route.is_pow
  have htrim := hfit.trim h.arity hQ (Nat.le_trans hlo (by omega))
  exact ⟨u,v,_,off,z,x,_,route,hu,hv,htrim,hlo,hm',by omega,hgrid,
    (h.terminal _ _ _ hu hv hm' (by omega) _).mpr ⟨hbot,rfl⟩,hh⟩

/-- Coordinates are measured in steps of k-1, starting at the left endpoint. -/
def grid (k base d : Nat) (i : Int) := base + (i+(d:Int)).toNat * (k-1)

theorem on_grid {base j n : Nat} (hk : 3 ≤ k)
    (h₀ : HasForest w k a b l base r)
    (hn : HasForest w k a b l (base+n*(k-1)) r) (hj : j ≤ n) :
    HasForest w k a b l (base+j*(k-1)) r := by
  have hs := (root_bounds (by omega) hn).1
  have hle := Nat.mul_le_mul_right (k-1) hj
  have hp := (root_bounds (by omega) h₀).2
  by_cases ht : j=0
  · simpa [ht]
  · have := Nat.le_mul_of_pos_left (k-1) (by omega : 0<j)
    apply realize hk (by omega) (by omega)
    rw [mod_of_forest hk h₀, show l+(base+j*(k-1))+r=l+base+r+j*(k-1) by omega,
      Nat.add_mul_mod_self_right]

theorem grid_convex {base d f : Nat} (hk : 3 ≤ k) (hl : l < k) (hr : r < k)
    (h₀ : HasForest w k a b l base r)
    (hn : HasForest w k a b l (base+(d+f)*(k-1)) r) :
    KaryBatch.ConvexOn (fun i => (optForest w k a b l (grid k base d i) r : Int)) (-(d:Int)) f := by
  intro i hi hj
  let j := (i-1+(d:Int)).toNat
  have h0 := on_grid (j:=j) hk h₀ hn (by unfold j;omega)
  have h2 := on_grid (j:=j+2) hk h₀ hn (by unfold j;omega)
  rw [Nat.add_mul j 2,← Nat.add_assoc] at h2
  have hc := forest_convex hk hl hr h0 h2
  have h1 : grid k base d i = base+j*(k-1)+(k-1) := by
    unfold grid
    rw [show (i+(d:Int)).toNat=j+1 by unfold j;omega,Nat.succ_mul,← Nat.add_assoc]
  have h3 : grid k base d (i+1) = base+j*(k-1)+2*(k-1) := by
    unfold grid
    rw [show (i+1+(d:Int)).toNat=j+2 by unfold j;omega,Nat.add_mul j 2,← Nat.add_assoc]
  dsimp only
  rw [h1,h3,show grid k base d (i-1) = base+j*(k-1) by rfl]
  omega

/-- A lower edge of the route/exit cloud recovers a real entry of optForest.
No soundness, tightness, convexity, or exact-divisibility assumptions. -/
theorem recover {base d f ca cb : Nat} (h : Window w k a b A B D P e S M T)
    (hl : l < k) (hr : r < k) (hs : S ≤ base+d*(k-1)) (hm : base+d*(k-1) ≤ M)
    (hn : 0 < d+f)
    (left : Point w k a b A B D e S M l r T base ca)
    (right : Point w k a b A B D e S M l r T (base+(d+f)*(k-1)) cb)
    (edge : ∀ i : Int, ∀ z : Nat, -(d:Int) ≤ i → i ≤ (f:Int) →
      Point w k a b A B D e S M l r T (grid k base d i) z →
       (i+d)*((cb:Int)-ca) ≤ ((d:Int)+f)*((z:Int)-ca)) :
    let y := base+d*(k-1)
    let val := (f:Int)*ca+(d:Int)*cb
    HasForest w k a b l y r ∧
    val = ((d:Int)+f)*(optForest w k a b l y r : Int) ∧
    val/((d:Int)+f) = (optForest w k a b l y r : Int) := by
  have h₀ := (point_sound h.arity h.margin h.terminal left).1
  have h₂ := (point_sound h.arity h.margin h.terminal right).1
  have h₁ := on_grid (j:=d) h.arity h₀ h₂ (by omega)
  have ht := point_tight h hl hr hs hm h₁
  let C := fun i z : Int => -(d:Int) ≤ i ∧ i ≤ (f:Int) ∧
    ∃ c : Nat, z=(c:Int) ∧ Point w k a b A B D e S M l r T (grid k base d i) c
  have e0 : grid k base d 0 = base+d*(k-1) := by simp [grid]
  have hc := grid_convex h.arity hl hr h₀ h₂
  refine ⟨h₁,?_⟩
  rw [← e0]
  apply KaryBatch.exact_chord _ _ _ C hc _ _ _ _ _ _ (by omega) (by omega) (by omega)
  · exact ⟨by omega,by omega,ca,rfl,by
      rw [show grid k base d (-(d:Int)) = base by
        unfold grid; rw [show -(d:Int) + (d:Int) = 0 by omega]; simp]
      exact left⟩
  · exact ⟨by omega,by omega,cb,rfl,by
      rw [show grid k base d f = base+(d+f)*(k-1) by
        unfold grid;rw [show ((f:Int)+d).toNat=d+f by omega]]
      exact right⟩
  · rintro i _ ⟨hi,hj,z,rfl,hz⟩
    exact edge i z hi hj hz
  · rintro i _ ⟨hi,hj,z,rfl,hz⟩
    exact ⟨hi,hj,Int.ofNat_le.mpr (point_sound h.arity h.margin h.terminal hz).2⟩
  · exact ⟨by omega,by omega,_,rfl,by rw [e0];exact ht⟩

end KaryAlphabetic.V6
