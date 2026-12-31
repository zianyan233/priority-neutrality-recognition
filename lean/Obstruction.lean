import Cut
import Mathlib.SetTheory.Cardinal.NatCard

/-! Necessity of a marked cycle. A proposed correction induces a permutation
of the gainers at a suitable cut; one more seat than can be filled is needed. -/
namespace Neutral
open Relation Finset
open scoped Classical
variable {A H : Type}

theorem onto_part [Finite A] (f : A → A) (I : Function.Injective f)
    (S : Set A) (a : ∀ d ∈ S, f d ∈ S) :
    ∀ i ∈ S, ∃ d ∈ S, f d = i := by
  let g : S → S := fun d => ⟨f d, a d d.property⟩
  have j : Function.Injective g := fun _ _ e => Subtype.ext (I (congrArg Subtype.val e))
  intro i s
  obtain ⟨x, h⟩ := Finite.injective_iff_surjective.mp j ⟨i, s⟩
  exact ⟨x, x.property, congrArg Subtype.val h⟩

/-- Among an acyclic selection of vertices, take one reaching no member. -/
theorem downstream [Fintype A] {R : Node A → Node A → Prop} (S : Set A)
    (ne : S.Nonempty) (none : ∀ i ∈ S, ¬TransGen R (.inr i) (.inr i)) :
    ∃ i ∈ S, ∀ j ∈ S, ¬TransGen R (.inr i) (.inr j) := by
  let D (i : A) := univ.filter (fun j => j ∈ S ∧ TransGen R (.inr i) (.inr j))
  obtain ⟨z, hz⟩ := ne
  obtain ⟨i, a, m⟩ := (univ.filter (· ∈ S)).exists_min_image
    (fun i => (D i).card) ⟨z, by simpa⟩
  have hi := (mem_filter.mp a).2
  refine ⟨i, hi, ?_⟩
  intro j sj ij
  have sub : D j ⊂ D i := by
    constructor
    · intro k hk
      obtain ⟨_, sk, jk⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_univ _, sk, ij.trans jk⟩
    · intro h
      have e : j ∈ D i := mem_filter.mpr ⟨mem_univ _, sj, ij⟩
      exact none j sj (mem_filter.mp (h e)).2.2
  exact (not_lt_of_ge (m j (mem_filter.mpr ⟨mem_univ _, sj⟩))) (card_lt_card sub)

namespace Trace
variable {P : Market A H} (T : Trace P)
variable {W : Set (Node A)} {ν : A ≃ H}

theorem forced_owner (C : T.closed W) (c : P.correction T.goal ν)
    (barrier : ∀ d, P.violated T.goal d → P.u d (T.goal d) < P.u d (ν d) →
      (.inr d : Node A) ∉ W)
    (d : A) (g : P.u d (T.atCut W d) < P.u d (ν d)) :
    let i := (T.atCut W).symm (ν d)
    P.u i (T.atCut W i) < P.u i (ν i) := by
  let i := (T.atCut W).symm (ν d)
  have seat : T.atCut W i = ν d := (T.atCut W).apply_symm_apply _
  have diff : i ≠ d := by
    intro e
    rw [e] at seat
    exact (ne_of_lt g) (congrArg (P.u d) seat)
  have high : P.p (ν d) d < P.p (ν d) i := by
    apply lt_of_le_of_ne _ (fun e => diff (P.strictP _ e).symm)
    by_contra! u
    obtain ⟨w, v⟩ := T.violation_cut C (d := d) ⟨ν d, g, u⟩
    rw [T.settled C w] at g
    exact barrier d v g w
  change P.u i (T.atCut W i) < P.u i (ν i)
  rw [seat]
  by_contra! u
  have strict := lt_of_le_of_ne u (fun e => diff (ν.injective (P.strictU _ e)))
  have v : P.violated ν i := ⟨ν d, strict, by rwa [Equiv.symm_apply_apply]⟩
  have b := (T.final_cap C i).trans (c.2 i v)
  rw [seat] at b
  exact not_lt_of_ge b strict

theorem correction_flagged [Fintype A] (c : P.correction T.goal ν) : T.flagged := by
  by_contra n
  let S := {i | P.violated T.goal i ∧ P.u i (T.goal i) < P.u i (ν i)}
  obtain ⟨i, si, min⟩ := downstream (R := T.edge) S c.1
    (fun j sj u => n ⟨j, sj.1, u⟩)
  let W := {x | TransGen T.edge (.inr i) x}
  have C : T.closed W := fun _ _ a b => TransGen.tail a b
  have next : ∀ x, T.edge (.inr i) x → x ∈ W := fun _ h => TransGen.single h
  let J := {d | P.u d (T.atCut W d) < P.u d (ν d)}
  let f : A → A := fun d => (T.atCut W).symm (ν d)
  have I : Function.Injective f := (T.atCut W).symm.injective.comp ν.injective
  have maps : ∀ d ∈ J, f d ∈ J :=
    T.forced_owner C c (fun d v g => min d ⟨v, g⟩)
  have pre : ∀ d ∈ J, f d = i ∨ (.inr (f d) : Node A) ∈ W →
      (.inr d : Node A) ∈ W := by
    intro d jd q
    have all : ∀ x, T.edge (.inr (f d)) x → x ∈ W := by
      rcases q with h|w
      · rw [h]; exact next
      · exact fun _ => C w
    have e : T.goal (f d) = ν d :=
      (T.fixed C all).symm.trans ((T.atCut W).apply_symm_apply _)
    by_contra b
    obtain ⟨x, hit, out⟩ := T.live_hit C (h := ν d) ⟨b, jd⟩
    rw [← e] at hit
    exact out (all _ (Or.inr ⟨d, hit⟩))
  have ji : i ∈ J := by
    change P.u i (T.atCut W i) < _
    rw [T.fixed C next]
    exact si.2
  have g := onto_part f I J maps
  let K := {d | d ∈ J ∧ (.inr d : Node A) ∈ W}
  have stay : ∀ a ∈ K, ∃ d ∈ K, f d = a := by
    rintro a ⟨j, w⟩
    obtain ⟨d, jd, rfl⟩ := g a j
    exact ⟨d, ⟨jd, pre d jd (Or.inr w)⟩, rfl⟩
  let inv : A → A := fun d => ν.symm (T.atCut W d)
  have undo : ∀ d, inv (f d) = d := by
    intro d
    simp [inv, f]
  have invK : ∀ a ∈ K, inv a ∈ K := by
    intro a k
    obtain ⟨d, kd, rfl⟩ := stay a k
    rwa [undo]
  have inj : Function.Injective inv := ν.symm.injective.comp (T.atCut W).injective
  obtain ⟨d, jd, fd⟩ := g i ji
  obtain ⟨b, kb, e⟩ := onto_part inv inj K invK d ⟨jd, pre d jd (Or.inl fd)⟩
  have bi := inj (e.trans ((undo d).symm.trans (congrArg inv fd)))
  exact min i si (bi ▸ kb.2 : (.inr i : Node A) ∈ W)

#print axioms correction_flagged
end Trace
end Neutral
