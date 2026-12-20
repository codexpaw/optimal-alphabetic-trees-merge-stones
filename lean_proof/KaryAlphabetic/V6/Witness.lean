import KaryAlphabetic.V6.Transfer
import KaryAlphabetic.V6.Batch
namespace KaryAlphabetic.V6

variable {w : Nat → Nat} {k a b p i j l m r A B D P Q u v c e M : Nat}

def cap (k D P : Nat) := 2*D+k*P+2*(k-1)

def Witness (w : Nat → Nat) (k a b A B D P l m r e : Nat) : Prop :=
  ∃ u v Q off c x, Route w k A B a b D l r u v Q off c ∧
    u < k ∧ v < k ∧ Q ≤ k^e ∧ x ≤ max m (k*P+2*(k-1)) ∧
    ((Q*m : Nat):Int) + off = (x:Int) ∧
    HasForest w k A B u x v ∧ optForest w k a b l m r = c + optForest w k A B u x v

/-- P < k^e (m-D) suffices for a tight route using at most e expansions.
This single induction covers both the inner and outer batch modes. -/
theorem route_exists (hk : 3 ≤ k) (sp : Spine w P A B a b D)
    (hl : l < k) (hr : r < k) (hm : D < m) (hp : P < k^e*(m-D))
    (hf : HasForest w k a b l m r) : Witness w k a b A B D P l m r e := by
  induction sp generalizing l m r e with
  | stop =>
    exact ⟨l,r,1,0,0,m,.stop l r,hl,hr,Nat.pow_pos (by omega),
      Nat.le_max_left ..,by simp,hf,by simp⟩
  | @step a b p i j D s rest next =>
    have pos : 0 < loss a b i j := by
      have ha := s.ha
      have hb := s.hb
      rcases s.side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold loss <;> omega
    induction e using Nat.strongRecOn generalizing l m r with
    | ind e smaller =>
      rcases pruning_ok w k a b p l m r hk s.ha s.hb s.peak s.tie hl hr hf with
        ⟨hu,hu',he⟩ | ⟨_,hc⟩
      · have hle : m ≤ P := Nat.le_trans (of_decide_eq_true hu) s.bound
        cases e with
        | zero => simp at hp; omega
        | succ f =>
          have hmul := Nat.mul_le_mul_right m hk
          have hp' : P < k^f * (k*m+l+r-(loss a b i j+D)) := by
            rw [Nat.pow_succ,Nat.mul_assoc] at hp
            apply Nat.lt_of_lt_of_le hp
            apply Nat.mul_le_mul_left
            have h := Nat.le_mul_of_pos_left (loss a b i j+D) (by omega : 0 < k)
            rw [Nat.mul_sub]
            omega
          obtain ⟨u,v,Q,off,c,x,hpath,hu,hv,hQ,hx,hgrid,hbot,hh⟩ :=
            smaller f (by omega) (l:=0) (r:=0)
              (by omega) (by omega) (by omega) hp' hu'
          refine ⟨u,v,k*Q,off+↑(Q*(l+r)),rangeSum w a (b-a)+c,x,
            .up (by omega) (Nat.lt_of_le_of_lt s.ha s.hb) hl hr hpath,hu,hv,
            ?_,?_,?_,hbot,by omega⟩
          · rw [Nat.pow_succ',Nat.mul_le_mul_left_iff (by omega)]
            exact hQ
          · have h := Nat.mul_le_mul_left k hle
            omega
          · rw [show k*m+l+r=k*m+(l+r) by omega,Nat.mul_add,
                ← Nat.mul_assoc,Nat.mul_comm Q k] at hgrid
            omega
      · obtain ⟨s',t',d,z,hedge,hs,ht,hd,hf',he⟩ :=
          edge_complete hk s.ha s.hb hl hr s.side (by omega) hc
        have hp' : P < k^e*(m-d-D) :=
          Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_left _ (by omega))
        obtain ⟨u,v,Q,off,c,x,hpath,hu,hv,hQ,hx,hgrid,hbot,hh⟩ :=
          next hs ht (by omega) hp' hf'
        refine ⟨u,v,Q,off-↑(Q*d),z+c,x,.cut s.ha s.hb s.canon hedge hd hpath,hu,hv,hQ,
          by omega,?_,hbot,by omega⟩
        have hh' : Q*(m-d)+Q*d=Q*m := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega

theorem inner_room {R T : Nat} (hk : 3 ≤ k) (hd : 1 ≤ D)
    (hg : 8*k*D ≤ R) (hr : R ≤ k*T+2*(k-1)) (hp : P ≤ 2*R) :
    2*D+2 < T ∧ P < k^2*(T-D) := by
  obtain ⟨ht,hg'⟩ := KaryBatch.threshold_room k R D T hk hd hg hr
  refine ⟨hg',?_⟩
  rw [Nat.pow_two]
  apply Nat.lt_of_not_le
  intro no
  have := KaryBatch.multiplier_cut k R D T (k*k) hk hd ht hr (Nat.le_trans no hp)
  omega

theorem outer_room (hk : 3 ≤ k) :
    2*D+2 < cap k D P+1 ∧ P < k^0*(cap k D P+1-D) := by
  obtain ⟨h,h'⟩ := KaryBatch.pure_cut (cap k D P+1) k P D D hk (Nat.le_refl _)
    (by unfold cap;omega)
  simpa using And.intro h' h

end KaryAlphabetic.V6
