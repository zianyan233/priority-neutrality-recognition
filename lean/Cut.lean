import Trace

/-! Replay an arbitrary closed cut. Prove demand and priority invariants
directly from the ordering of the elementary steps. -/
namespace Neutral.Trace
open scoped Classical
variable {A H : Type} {P : Market A H} (T : Trace P)
variable {W : Set (Node A)}

noncomputable def replay (W : Set (Node A)) : ℕ → A ≃ H
  | 0 => T.m 0
  | r+1 => if (.inl r : Node A) ∈ W then (T.take r).symm.trans (replay W r)
           else replay W r

noncomputable abbrev atCut (W : Set (Node A)) := T.replay W T.k

theorem inverse_seat (r : ℕ) (i : A) :
    T.m r ((T.take r).symm i) = T.m (r+1) i := by
  rw [← T.take_eq r ((T.take r).symm i), Equiv.apply_symm_apply]

theorem inverse_moves {r : ℕ} {i : A} (h : T.moves r i) :
    T.moves r ((T.take r).symm i) := by
  intro e
  rw [T.inverse_seat] at e
  have u := (T.m (r+1)).injective e
  exact h ((congrArg (T.m r) u).trans (T.inverse_seat r i))

theorem same_step {r : ℕ} {i : A}
    (a : ¬ ((.inl r : Node A) ∈ W ∧ T.moves r i)) :
    T.replay W (r+1) i = T.replay W r i := by
  rw [replay]
  split
  next hw =>
    have b : T.m r i = T.m (r+1) i := not_not.mp (fun m => a ⟨hw, m⟩)
    have c := (T.m r).injective ((T.inverse_seat r i).trans b.symm)
    exact congrArg (T.replay W r) c
  next => rfl

theorem previous (C : T.closed W) {r s : ℕ} {i : A}
    (w : (.inl r : Node A) ∈ W) (m : T.moves r i) (l : s < r)
    (e : T.moves s i) : (.inl s : Node A) ∈ W :=
  C w ⟨i, m, Or.inl ⟨s, rfl, l, e⟩⟩

theorem all_prior (C : T.closed W) (r : ℕ) (i : A)
    (a : ∀ s < r, T.moves s i → (.inl s : Node A) ∈ W) :
    T.replay W r i = T.m r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    by_cases m : T.moves r i
    · have w := a r (Nat.lt_succ_self _) m
      rw [replay, ite_eq_left w, Equiv.trans_apply]
      rw [ih _ (fun s l e => T.previous C w (T.inverse_moves m) l e), T.inverse_seat]
    · rw [T.same_step (fun b => m b.2), ih i (fun s l => a s (Nat.lt_succ_of_lt l))]
      exact not_not.mp m

theorem selected (C : T.closed W) {r : ℕ} {i : A}
    (w : (.inl r : Node A) ∈ W) (m : T.moves r i) :
    T.replay W r i = T.m r i ∧ T.replay W (r+1) i = T.m (r+1) i := by
  refine ⟨T.all_prior C r i (fun _ => T.previous C w m), T.all_prior C (r+1) i ?_⟩
  intro s l e
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with h|rfl
  · exact T.previous C w m h e
  · exact w

theorem replay_mono (C : T.closed W) (i : A) :
    Monotone fun t => P.u i (T.replay W t i) := by
  apply monotone_nat_of_le_succ
  intro t
  by_cases h : (.inl t : Node A) ∈ W ∧ T.moves t i
  · have p := T.selected C h.1 h.2
    rw [p.1, p.2]
    exact T.up t i
  · rw [T.same_step h]

theorem stopped (C : T.closed W) {r : ℕ} {i : A}
    (w : (.inl r : Node A) ∉ W) (m : T.moves r i) (t : ℕ) (b : r ≤ t) :
    T.replay W t i = T.replay W r i := by
  induction t, b using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    refine (T.same_step ?_).trans ih
    rintro ⟨wt, mt⟩
    rcases h.eq_or_lt with z|l
    · exact w (z.symm ▸ wt)
    · exact w (T.previous C wt mt l m)

theorem earlier (C : T.closed W) (i : A) (t : ℕ) :
    P.u i (T.replay W t i) ≤ P.u i (T.m t i) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    by_cases h : (.inl t : Node A) ∈ W ∧ T.moves t i
    · rw [(T.selected C h.1 h.2).2]
    · rw [T.same_step h]
      exact ih.trans (T.up t i)

theorem initial (C : T.closed W) (i : A) :
    P.u i (T.m 0 i) ≤ P.u i (T.atCut W i) := T.replay_mono C i (Nat.zero_le T.k)

theorem final_cap (C : T.closed W) (i : A) :
    P.u i (T.atCut W i) ≤ P.u i (T.goal i) := T.earlier C i T.k

theorem last_step (C : T.closed W) (i : A) (t : ℕ) :
    T.replay W t i = T.m 0 i ∨
    ∃ r, (.inl r : Node A) ∈ W ∧ T.moves r i ∧ T.replay W t i = T.m (r+1) i := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    by_cases h : (.inl t : Node A) ∈ W ∧ T.moves t i
    · exact Or.inr ⟨t, h.1, h.2, (T.selected C h.1 h.2).2⟩
    · rw [T.same_step h]
      exact ih

theorem school_bound (C : T.closed W) (h : H) :
    P.p h (T.goal.symm h) ≤ P.p h ((T.atCut W).symm h) := by
  obtain ⟨i, rfl⟩ := (T.atCut W).surjective h
  rw [Equiv.symm_apply_apply]
  obtain ⟨t, e⟩ : ∃ t, T.atCut W i = T.m t i := by
    rcases T.last_step C i T.k with e|⟨r, _, _, e⟩
    · exact ⟨0, e⟩
    · exact ⟨r+1, e⟩
  rw [e]
  simpa only [Equiv.symm_apply_apply] using T.floorP t (T.m t i)

def live (W : Set (Node A)) (h : H) (d : A) :=
  (.inr d : Node A) ∉ W ∧ P.u d (T.atCut W d) < P.u d h

theorem fixed (C : T.closed W) {i : A}
    (a : ∀ x, T.edge (.inr i) x → x ∈ W) : T.atCut W i = T.goal i :=
  T.all_prior C _ i (fun s _ m => a _ (Or.inl ⟨s, rfl, m⟩))

theorem settled (C : T.closed W) {i : A} (t : (.inr i : Node A) ∈ W) :
    T.atCut W i = T.goal i := T.fixed C (fun _ => C t)

theorem hit_live (C : T.closed W) {x : Node A} {d : A} {h : H}
    (a : T.hit d h x) (u : x ∉ W) : T.live W h d := by
  cases x with
  | inl r =>
    have m := T.hit_move a
    have f : T.atCut W d = T.replay W r d := T.stopped C u m _ (T.early m).le
    refine ⟨fun t => u (C t (Or.inl ⟨r, rfl, m⟩)), ?_⟩
    rw [f]
    exact lt_of_le_of_lt (T.earlier C d r) a.1
  | inr i =>
    obtain ⟨rfl, e⟩ := a
    exact ⟨u, lt_of_le_of_lt (T.final_cap C i) e⟩

theorem live_hit (C : T.closed W) {d : A} {h : H} (a : T.live W h d) :
    ∃ x, T.hit d h x ∧ x ∉ W := by
  obtain ⟨x, b⟩ := T.hit_exists (lt_of_le_of_lt (T.initial C d) a.2)
  refine ⟨x, b, ?_⟩
  intro w
  cases x with
  | inr i => exact a.1 (b.1 ▸ w)
  | inl r =>
    have m := T.hit_move b
    have e := (T.selected C w m).2
    have z := T.replay_mono C d (Nat.succ_le_of_lt (T.early m))
    change P.u d (T.replay W (r+1) d) ≤ P.u d (T.atCut W d) at z
    rw [e] at z
    exact not_lt_of_ge (b.2.trans z) a.2

theorem violation_cut (C : T.closed W) {d : A} (v : P.violated (T.atCut W) d) :
    (.inr d : Node A) ∈ W ∧ P.violated T.goal d := by
  obtain ⟨h, u, p⟩ := v
  obtain ⟨i, rfl⟩ := (T.atCut W).surjective h
  rw [Equiv.symm_apply_apply] at p
  suffices t : (.inr d : Node A) ∈ W by
    have z := T.school_bound C (T.atCut W i)
    rw [Equiv.symm_apply_apply] at z
    rw [T.settled C t] at u
    exact ⟨t, _, u, lt_of_le_of_lt z p⟩
  by_contra n
  obtain ⟨x, hit, out⟩ := T.live_hit C ⟨n, u⟩
  rcases T.last_step C i T.k with e|⟨r, w, m, e⟩
  · change T.atCut W i = _ at e
    rw [e] at p u
    apply T.start d
    refine ⟨T.m 0 i, lt_of_le_of_lt (T.initial C d) u, ?_⟩
    rwa [Equiv.symm_apply_apply]
  · change T.atCut W i = _ at e
    rw [e, ← T.inverse_seat r i] at p hit
    apply out
    apply C w
    refine ⟨_, T.inverse_moves m, Or.inr ⟨d, hit, ?_⟩⟩
    rwa [Equiv.apply_symm_apply]

#print axioms live_hit
#print axioms hit_live
#print axioms violation_cut
end Neutral.Trace
