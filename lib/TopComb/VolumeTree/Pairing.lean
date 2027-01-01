module

public import TopComb.VolumeTree.Ridges
public import Mathlib.Algebra.Field.ZMod

/-!
# Pairing and the losing component

The first possible leading boundary coefficient at a ridge is attained by the
indicator of the component of the smaller root. This determines the persistence
pair without passing to the Alexander dual filtration.
-/

@[expose] public section

noncomputable section

open Finsupp TauCeti TauCeti.OrderedSimplicialChain TopComb.PersistentVolume

namespace TopComb.VolumeTree

variable {V P : Type*} [LinearOrder V] [Fintype V] [LinearOrder P] {K : AbstractSimplicialComplex V}
  {X : Filtration K P} {q : ℕ}
  {b : K.RealizationCell q} {d : K.RealizationCell (q + 1)}
  {z : OrderedSimplicialChain K (ZMod 2) (q + 1)}

namespace Dual

variable (D : Dual X q)

/-- Characteristic chain of the component containing a given root. -/
def component (b : K.RealizationCell q) (d : K.RealizationCell (q + 1)) :
    OrderedSimplicialChain K (ZMod 2) (q + 1) :=
  Finsupp.equivFunOnFinite.symm (fun a =>
    if (D.before b).root (inside X a) = inside X d then 1 else 0)

theorem support_iff (a : K.RealizationCell (q + 1)) :
    a ∈ (D.component b d).support ↔ (D.before b).root (inside X a) = inside X d := by
  rw [Finsupp.mem_support_iff]
  simp [component]

theorem read_component (x : Node X q) :
    read (D.component b d) x = if (D.before b).root x = inside X d then 1 else 0 := by
  rcases node_cases x with rfl | ⟨a, rfl⟩
  · have h := (D.valid_before b).mono ((D.valid_before b).reaches (outside X q))
    have hn := ((inside_lt_outside X d).trans_le h).ne'
    simp [hn]
  · simp [component]

theorem component_top (hl : D.lo (D.before b) b = inside X d)
    (hlt : D.lo (D.before b) b < D.hi (D.before b) b) :
    IsTop (F := ZMod 2) X.time (boundary (ZMod 2) q (D.component b d)) b := by
  have hv := D.valid_before b
  have hc (x : Node X q) :
      read (D.component b d) x = read (D.component b d) ((D.before b).root x) := by
    rw [D.read_component, D.read_component, hv.fixed]
  refine ⟨(D.leading_iff hc).mpr ?_, D.constant_iff.mpr hc⟩
  obtain ⟨h₁, h₂⟩ := D.toEnds.roots _ b hv
  rw [D.read_component, D.read_component, h₁, h₂, ← hl, ite_eq_left rfl, ite_eq_right hlt.ne']
  exact one_ne_zero

theorem component_le {a : K.RealizationCell (q + 1)} (ha : a ∈ (D.component b d).support) :
    X.time a ≤ X.time d := by
  have hv := D.valid_before b
  exact inside_le.mp ((hv.mono (hv.reaches _)).trans_eq ((D.support_iff a).mp ha))

omit [Fintype V] [LinearOrder V] in
theorem read_ne {x : Node X q} (hx : read z x ≠ 0) :
    ∃ a ∈ z.support, inside X a = x := by
  rcases node_cases x with rfl | ⟨a, rfl⟩
  · exact (hx rfl).elim
  · exact ⟨a, mem_support_iff.mpr hx, rfl⟩

theorem leading_iff_lo (C : Set (K.RealizationCell (q + 1)))
    (hC : ∀ a c, X.time a ≤ X.time c → c ∈ C → a ∈ C) :
    IsLeading (F := ZMod 2) X.time (segmentImage (boundary (K := K) (ZMod 2) q) C) b ↔
      D.lo (D.before b) b < D.hi (D.before b) b ∧
      ∃ a ∈ C, D.lo (D.before b) b = inside X a := by
  have hle := D.toEnds.le (D.before b) b
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hh⟩
    have hn := (D.leading_iff (D.constant_iff.mp hh.2)).mp hh.1
    refine ⟨hle.lt_of_ne (fun he => hn (congrArg _ he)), ?_⟩
    have hex : ∃ c ∈ C, D.lo (D.before b) b ≤ inside X c := by
      by_cases h : read z (D.lo (D.before b) b) = 0
      · obtain ⟨c, hc, he⟩ := read_ne (z := z) (x := D.hi (D.before b) b)
          (fun e => hn (h.trans e.symm))
        exact ⟨c, (mem_supported _ _).mp hz hc, hle.trans_eq he.symm⟩
      · obtain ⟨c, hc, he⟩ := read_ne h
        exact ⟨c, (mem_supported _ _).mp hz hc, he.ge⟩
    obtain ⟨c, hc, hl⟩ := hex
    rcases node_cases (D.lo (D.before b) b) with he | ⟨a, he⟩
    · rw [he] at hl
      exact ((inside_lt_outside X c).not_ge hl).elim
    · rw [he] at hl
      exact ⟨a, hC _ c (inside_le.mp hl) hc, he⟩
  · rintro ⟨hlt, a, ha, he⟩
    exact ⟨_, ⟨D.component b a, (mem_supported _ _).mpr
      (fun i hi => hC _ _ (D.component_le hi) ha), rfl⟩, D.component_top he hlt⟩

/-- Theorem 9(i), including the ridge and cell labels of the merge. -/
theorem paired_iff :
    X.Paired (ZMod 2) b d ↔ ∃ y, (b, inside X d, y) ∈ D.tree.edges := by
  unfold Filtration.Paired IsPaired
  rw [D.leading_iff_lo _ (fun _ _ h h' => h.trans h'),
    D.leading_iff_lo _ (fun _ _ h h' => h.trans_lt h')]
  constructor
  · rintro ⟨⟨hlt, c, hc, he⟩, hn⟩
    have heq := (X.time_injective _) (le_antisymm (show X.time c ≤ X.time d from hc)
      (not_lt.mp fun h => hn ⟨hlt, c, h, he⟩))
    subst c
    exact ⟨_, (D.edge_iff _ _ _).mpr ⟨hlt, he.symm, rfl⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨hlt, he, -⟩ := (D.edge_iff _ _ _).mp hy
    refine ⟨⟨hlt, d, le_rfl, he.symm⟩, ?_⟩
    rintro ⟨-, c, hc, he'⟩
    have h : X.time c < X.time d := hc
    exact h.ne (congrArg X.time (inside_injective (he.trans he')).symm)

theorem contains (hz : X.IsVolume b d z) :
    (D.component b d).support ⊆ z.support := by
  have hd : z d = 1 := by
    obtain ⟨w, hw, he⟩ := hz.support
    have hwd : w d = 0 := (mem_supported' _ _).mp hw d (fun h => h.2.false)
    rw [he, Finsupp.add_apply, Finsupp.single_eq_same, hwd, add_zero]
  have hc := D.constant_iff.mp hz.zero_of_later
  intro a ha
  have h := hc (inside X a)
  rw [(D.support_iff a).mp ha, read_inside, read_inside, hd] at h
  exact mem_support_iff.mpr (by rw [h]; exact one_ne_zero)

end Dual
end TopComb.VolumeTree
