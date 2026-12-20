import KaryAlphabetic.V6.Pruning
/-! Semantics of the shift and expansion summaries along an arbitrary Cartesian spine.
Each local light cost is a true forest-table entry. -/
namespace KaryAlphabetic.V6

/-- Leave the interval [a,b) via one of its children [i,j).
The destination state and decrement do not depend on the input middle count. -/
inductive Edge (w : Nat → Nat) (k a b p l r : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | rb {s} (f : HasForest w k a p l s 0) :
    Edge w k a b p l r (p+1) b 0 r (s+1) (optForest w k a p l s 0)
  | rc {s u v} (e : u+v=k-1) (f : HasForest w k a p l s u) :
    Edge w k a b p l r (p+1) b v r (s+1) (optForest w k a p l s u + w p)
  | rd {t} (e : t<l) (f : HasForest w k a p t 0 0) :
    Edge w k a b p l r (p+1) b (l-1-t) r 0 (optForest w k a p t 0 0 + w p)
  | lb {s} (f : HasForest w k (p+1) b 0 s r) :
    Edge w k a b p l r a p l 0 (s+1) (optForest w k (p+1) b 0 s r)
  | lc {s u v} (e : u+v=k-1) (f : HasForest w k (p+1) b v s r) :
    Edge w k a b p l r a p l u (s+1) (w p + optForest w k (p+1) b v s r)
  | le {t} (e : t<r) (f : HasForest w k (p+1) b 0 0 (r-1-t)) :
    Edge w k a b p l r a p l t 0 (w p + optForest w k (p+1) b 0 0 (r-1-t))

variable {w : Nat → Nat} {k a b p i j l m r u v d c : Nat}

theorem edge_sound (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b)
    (h : Edge w k a b p l r i j u v d c) (hm : d < m)
    (hf : HasForest w k i j u (m-d) v) :
    HasForest w k a b l m r ∧ optForest w k a b l m r ≤ c + optForest w k i j u (m-d) v := by
  apply cartesian_dp_sound w k a b p _ _ _ _ (by omega) ha hb
  right
  cases h with
  | @rb s f => exact .inl ⟨by omega,s,m-(s+1),by omega,f,hf,rfl⟩
  | @rc s t z e f => exact .inr (.inl ⟨by omega,s,m-(s+1),_,_,by omega,e,f,hf,rfl⟩)
  | @rd t e f => exact .inr (.inr (.inl ⟨t,e,f,hf,rfl⟩))
  | @lb s f => exact .inl ⟨by omega,m-(s+1),s,by omega,hf,f,by omega⟩
  | @lc s t z e f => exact .inr (.inl ⟨by omega,m-(s+1),s,_,_,by omega,e,hf,f,by omega⟩)
  | @le t e f => exact .inr (.inr (.inr ⟨_,e,hf,f,by simp only [Nat.sub_zero];omega⟩))

def Towards (a b p i j : Nat) := (i = p+1 ∧ j = b) ∨ (i = a ∧ j = p)
def loss (a b i j : Nat) := (b-a)-(j-i)

theorem edge_complete (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b) (hl : l < k) (hr : r < k)
    (hdir : Towards a b p i j) (hm : loss a b i j < m)
    (h : Child w k a b p l m r c) :
    ∃ u v d z, Edge w k a b p l r i j u v d z ∧
      u < k ∧ v < k ∧ d ≤ loss a b i j ∧ HasForest w k i j u (m-d) v ∧
      c = z + optForest w k i j u (m-d) v := by
  unfold loss at *
  rcases hdir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases h with ⟨_,s,t,he,f,g,e⟩|⟨_,s,t,u,v,he,hu,f,g,e⟩|⟨t,ht,f,g,e⟩|⟨t,ht,f,_,_⟩
    · have := (root_bounds (by omega) f).1
      refine ⟨_,_,_,_,.rb f,by omega,hr,by omega,?_,?_⟩ <;> rwa [show m-(s+1)=t by omega]
    · have := (root_bounds (by omega) f).1
      refine ⟨_,_,_,_,.rc hu f,by omega,hr,by omega,?_,?_⟩ <;> rwa [show m-(s+1)=t by omega]
    · exact ⟨_,_,_,_,.rd ht f,by omega,hr,Nat.zero_le _,g,e⟩
    · have := (root_bounds (by omega) f).1
      omega
  · rcases h with ⟨_,s,t,he,f,g,e⟩|⟨_,s,t,u,v,he,hu,f,g,e⟩|⟨t,ht,_,g,_⟩|⟨t,ht,f,g,e⟩
    · have := (root_bounds (by omega) g).1
      refine ⟨_,_,_,_,.lb g,hl,by omega,by omega,?_,?_⟩ <;> rw [show m-(t+1)=s by omega]
      · exact f
      · omega
    · have := (root_bounds (by omega) g).1
      refine ⟨_,_,_,_,.lc hu g,hl,by omega,by omega,?_,?_⟩ <;> rw [show m-(t+1)=s by omega]
      · exact f
      · omega
    · have := (root_bounds (by omega) g).1
      omega
    · exact ⟨_,_,_,_,.le ht g,hl,by omega,Nat.zero_le _,f,by simp only [Nat.sub_zero];omega⟩

structure Split (w : Nat → Nat) (P a b p i j : Nat) : Prop where
  ha : a ≤ p
  hb : p < b
  peak : ∀ x, a ≤ x → x < b → w x ≤ w p
  tie : w p = 0 → p = a
  bound : ratio (rangeSum w a (b-a)) (w p) ≤ P
  canon : p = pivot w a (b-a)
  side : Towards a b p i j

/-- D is exactly the total number of deleted leaves. P is a ratio bound. -/
inductive Spine (w : Nat → Nat) (P A B : Nat) : Nat → Nat → Nat → Prop
  | stop : Spine w P A B A B 0
  | step {a b p i j D} (s : Split w P a b p i j) (rest : Spine w P A B i j D) :
      Spine w P A B a b (loss a b i j + D)

variable {P A B D Q z : Nat} {off : Int}

theorem Spine.size (h : Spine w P A B a b D) : B-A+D=b-a := by
  induction h with
  | stop => omega
  | step s _ ih =>
    obtain ⟨_,_,_,_,_,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := s <;> unfold loss <;> omega

/-- Raw affine paths. No optimality or realizability is required of the input row.
The arithmetic composition order is the one used in the V6 cost model. -/
inductive Route (w : Nat → Nat) (k A B : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int → Nat → Prop
  | stop (l r : Nat) : Route w k A B A B 0 l r l r 1 0 0
  | cut {a b p i j l r s t d z D u v Q : Nat} {off : Int} {c : Nat}
    (ha : a ≤ p) (hb : p < b) (canon : p = pivot w a (b-a)) (e : Edge w k a b p l r i j s t d z)
    (hd : d ≤ loss a b i j)
    (sub : Route w k A B i j D s t u v Q off c) :
    Route w k A B a b (loss a b i j+D) l r u v Q (off-↑(Q*d)) (z+c)
  | up {a b D l r u v Q : Nat} {off : Int} {c : Nat} (hd : 0 < D) (hab : a < b) (hl : l < k) (hr : r < k)
    (sub : Route w k A B a b D 0 0 u v Q off c) :
    Route w k A B a b D l r u v (k*Q) (off+↑(Q*(l+r))) (rangeSum w a (b-a)+c)

theorem Route.safe (hk : 3 ≤ k) (h : Route w k A B a b D l r u v Q off c)
    (hm : D < m) :
    BlockShortcutSafe w k A B a b l r u v Q off c m := by
  induction h generalizing m with
  | stop => exact .refl _ _ _
  | cut ha hb _ e hd _ ih =>
    exact .stepChild _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
      (edge_sound hk ha hb e (by omega)) (ih (by omega))
  | up _ hab _ _ _ ih =>
    have := Nat.mul_le_mul_right m hk
    exact .expand _ _ _ _ _ _ _ _ _ _ (by omega) hab (ih (by omega))

theorem Route.bounds (hk : 3 ≤ k) (h : Route w k A B a b D l r u v Q off c) :
    0 < Q ∧ -(↑(Q*D) : Int) ≤ off ∧ off ≤ 2*((Q:Int)-1) := by
  induction h with
  | stop => simp
  | @cut a b p i j l r s t d z D u v Q off c ha hb _ e hd sub ih =>
    have h1 := Nat.mul_le_mul_left Q hd
    rw [Nat.mul_add]
    omega
  | @up a b D l r u v Q off c hd hab hl hr sub ih =>
    have h₁ := Nat.le_mul_of_pos_left (Q*D) (show 0 < k by omega)
    rw [← Nat.mul_assoc] at h₁
    have h₂ := Nat.mul_le_mul_left Q (show l+r+2 ≤ 2*k by omega)
    rw [Nat.mul_add,Nat.mul_comm Q 2,Nat.mul_left_comm,Nat.mul_comm Q k] at h₂
    omega
end KaryAlphabetic.V6
