module

public import TopComb.BaseBordism.GysinMaps
public import TopComb.FramedManifolds.EndForm
public import TopComb.FramedManifolds.Isotropy
public import TopComb.FramedManifolds.Retraction
public import TopComb.FramedManifolds.TopClass

@[expose] public section

/-!
# The form of the end of a bordism in `X × ℝ`

Let `Z ⊆ X × ℝ` be a closed oriented submanifold of dimension `d + 1`, `d = 2m`, `m` even, whose
part over `t ≤ -2` is `Y × (-∞, -2]`, whose part over `t ≥ a` is compact for each `a`, and that has
no points over some `t₁`. Let `U` be a class of `(X × ℝ, X × ℝ ∖ Z)` and `U'` its restriction to
`(X, X ∖ Y)`. For a functional `ξ` on `Hⁿ(X, X ∖ Q)`, `Y ⊆ Q`, the form `x ↦ ξ(i_!(x ⌣ x))` on
`Hᵐ(Y; ℝ)`, where `i_!` is the Gysin homomorphism of `U'`, has index zero, if its radical is
contained in the radical of each form `x ↦ Λ(x ⌣ x)`
(`TopComb.BaseBordism.cupIndex_gysin_eq_zero`).

The classes that extend over `Z` are isotropic, since the restriction of `i_!(x)` to the slices
`X × t` does not depend on `t`; duality for `Z` shows that a class that is orthogonal to them for
the boundary class of `Z` extends itself.
-/

noncomputable section

open Set Topology Module TauCeti TopologicalSpace
open TopComb.FramedManifolds

namespace TopComb.BaseBordism

/-- **Submanifolds of `X × ℝ` with a cylindrical end** `Y × (-∞, -2]` that are compact over `t ≥ a`
for each `a`. -/
structure HasCylinderEnd {X : Type*} [TopologicalSpace X] (Z : Set (X × ℝ)) (Y : Set X) :
    Prop where
  isClosed : IsClosed Z
  mem_iff : ∀ x t, t ≤ -2 → ((x, t) ∈ Z ↔ x ∈ Y)
  isCompact : ∀ a : ℝ, IsCompact (Z ∩ {p | a ≤ p.2})

namespace HasCylinderEnd

variable {X : Type} [TopologicalSpace X] {Z : Set (X × ℝ)} {Y : Set X} (H : HasCylinderEnd Z Y)
include H

theorem isCompact_end : IsCompact Y := by
  have h : Y = Prod.fst '' ((Z ∩ {p | (-3 : ℝ) ≤ p.2}) ∩ {p | p.2 ≤ -3}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, -3), ⟨⟨(H.mem_iff x (-3) (by norm_num)).2 hx, le_refl (-3 : ℝ)⟩,
        le_refl (-3 : ℝ)⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨⟨hx, -⟩, ht⟩, rfl⟩
      exact (H.mem_iff x t (le_trans ht (by norm_num))).1 hx
  rw [h]
  exact ((H.isCompact (-3)).inter_right (isClosed_le continuous_snd continuous_const)).image
    continuous_fst

/-- The part `t ≥ -3` of the submanifold. -/
def core : Compacts Z where
  carrier := {z | -3 ≤ z.1.2}
  isCompact' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert H.isCompact (-3) using 1
    ext p
    exact ⟨fun ⟨z, hz, hp⟩ => hp ▸ ⟨z.2, hz⟩, fun hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩⟩

/-- The homotopy `(x, t) ↦ (x, t + s c min(0, t + 2))`, `0 ≤ s ≤ 1`, that pushes the end down. -/
def push {c : ℝ} (hc : 0 ≤ c) : C(unitInterval × Z, Z) where
  toFun q := ⟨(q.2.1.1, q.2.1.2 + q.1 * c * min 0 (q.2.1.2 + 2)), by
    rcases le_total q.2.1.2 (-2) with ht | ht
    · refine (H.mem_iff _ _ ?_).2 ((H.mem_iff _ _ ht).1 q.2.2)
      have h₁ : (q.1 : ℝ) * c * min 0 (q.2.1.2 + 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg q.1.2.1 hc) (min_le_left _ _)
      linarith
    · rw [min_eq_left (by linarith), mul_zero, add_zero]
      exact q.2.2⟩
  continuous_toFun := by fun_prop

/-- **The end can be pushed out of every compact set.** -/
theorem exists_push (K' : Set Z) (hK' : IsCompact K') :
    ∃ (g : C(Z, Z)) (G : (ContinuousMap.id Z).Homotopy g),
      (∀ t, ∀ x ∉ H.core, G (t, x) ∉ H.core) ∧ ∀ x ∉ H.core, g x ∉ K' := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ z ∈ K', T ≤ z.1.2 := by
    obtain ⟨T, hT⟩ := (hK'.image (f := fun z : Z => z.1.2) (by fun_prop)).bddBelow
    exact ⟨T, fun z hz => hT ⟨z, hz, rfl⟩⟩
  let c : ℝ := max 0 (-T)
  have hc : 0 ≤ c := le_max_left _ _
  have hle (t : unitInterval) (x : Z) : (H.push hc (t, x)).1.2 ≤ x.1.2 := by
    have h₁ : (t : ℝ) * c * min 0 (x.1.2 + 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg t.2.1 hc) (min_le_left _ _)
    change x.1.2 + t * c * min 0 (x.1.2 + 2) ≤ x.1.2
    linarith
  refine ⟨(H.push hc).comp ⟨fun x => (1, x), by fun_prop⟩,
    { toContinuousMap := H.push hc
      map_zero_left := fun x => Subtype.ext (Prod.ext rfl ?_)
      map_one_left := fun x => rfl }, fun t x hx hx' => ?_, fun x hx hx' => ?_⟩
  · change x.1.2 + (0 : ℝ) * c * min 0 (x.1.2 + 2) = x.1.2
    ring
  · have h₁ : (-3 : ℝ) ≤ (H.push hc (t, x)).1.2 := hx'
    exact hx (show (-3 : ℝ) ≤ x.1.2 from h₁.trans (hle t x))
  · have h₁ : x.1.2 < -3 := not_le.1 hx
    have h₂ : T ≤ x.1.2 + (1 : ℝ) * c * min 0 (x.1.2 + 2) := hT _ hx'
    rw [min_eq_right (by linarith), one_mul] at h₂
    have h₃ : -T ≤ c := le_max_right _ _
    nlinarith

/-- The copy `Y × (-4)` in the end `t < -3`. -/
def endMap : C(Y, ((H.core : Set Z)ᶜ : Set Z)) where
  toFun y := ⟨⟨(y, -4), (H.mem_iff _ _ (by norm_num)).2 y.2⟩,
    not_le.2 (show (-4 : ℝ) < -3 by norm_num)⟩
  continuous_toFun := by fun_prop

/-- The projection of the end `t < -3` to `Y`. -/
def endProj : C(((H.core : Set Z)ᶜ : Set Z), Y) where
  toFun z := ⟨z.1.1.1, (H.mem_iff z.1.1.1 z.1.1.2 (by
    have : z.1.1.2 < -3 := not_le.1 z.2
    linarith)).1 z.1.2⟩
  continuous_toFun := by fun_prop

theorem absPull_endMap_endProj {k : Type} [CommRing k] (n : ℕ) (x : AbsH k Y n) :
    absPull H.endMap n (absPull H.endProj n x) = x := by
  rw [absPull_absPull, show H.endProj.comp H.endMap = ContinuousMap.id Y from rfl, absPull_id]

theorem absPull_endProj_endMap {k : Type} [CommRing k] (n : ℕ)
    (x : AbsH k ((H.core : Set Z)ᶜ : Set Z) n) :
    absPull H.endProj n (absPull H.endMap n x) = x := by
  have hV (u : ((H.core : Set Z)ᶜ : Set Z)) : u.1.1.2 < -3 := not_le.1 u.2
  have hl (t : unitInterval) (u : ((H.core : Set Z)ᶜ : Set Z)) :
      (1 - (t : ℝ)) * u.1.1.2 + t * (-4) < -3 := by
    have := hV u
    have h₀ := t.2.1
    have h₁ := t.2.2
    rcases eq_or_lt_of_le h₀ with h₂ | h₂
    · rw [← h₂]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 this.le)]
  let F : (ContinuousMap.id ((H.core : Set Z)ᶜ : Set Z)).Homotopy (H.endMap.comp H.endProj) :=
    { toFun := fun q => ⟨⟨(q.2.1.1.1, (1 - (q.1 : ℝ)) * q.2.1.1.2 + q.1 * (-4)),
        (H.mem_iff _ _ (by linarith [hl q.1 q.2])).2 (H.endProj q.2).2⟩, not_le.2 (hl q.1 q.2)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun u => Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
      map_one_left := fun u => Subtype.ext (Subtype.ext (Prod.ext rfl (by
        change (1 - (1 : ℝ)) * u.1.1.2 + 1 * (-4) = -4
        ring))) }
  rw [absPull_absPull, ← absPull_eq_of_homotopy F, absPull_id]

theorem mapsTo_slice : MapsTo (slice X (-4)) Yᶜ Zᶜ := fun x hx hx' =>
  hx ((H.mem_iff x (-4) (by norm_num)).1 hx')

end HasCylinderEnd

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Z : Set (X × ℝ)} {Y : Set X} {m d q n : ℕ}

/-- **The index of the end.** Let `Z ⊆ X × ℝ` be a closed oriented submanifold of dimension `d + 1`,
`d = 2m`, `m` even, with the cylindrical end `Y × (-∞, -2]` and without points over `t₁`. Let `U` be
a class of `(X × ℝ, X × ℝ ∖ Z)`, `ξ` a functional on `Hⁿ(X, X ∖ Q)`, `Z ⊆ Q × ℝ`, and `φ` the
functional `x ↦ ξ(i_!(x))` on `Hᵈ(Y; ℝ)`, for the Gysin homomorphism `i_!` of the restriction of
`U`. If each class of `Hᵐ(Y; ℝ)` in the radical of the form of `φ` is in the radical of the form of
every functional, then the index of the form of `φ` is `0`. -/
theorem cupIndex_gysin_eq_zero (H : HasCylinderEnd Z Y) {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G Z]
    (o : HomologicalOrientation Z G (finrank ℝ G)) (hG : d + 1 = finrank ℝ G) (hmd : m + m = d)
    [FiniteDimensional ℝ (AbsH ℝ Y m)] {t₁ : ℝ} (ht₁ : ∀ x, (x, t₁) ∉ Z) {Q : Set X}
    (hZQ : ∀ p ∈ Z, p.1 ∈ Q) (hYQ : Y ⊆ Q) (hn : d + q = n) (U : PairH ℝ (X × ℝ) Zᶜ q)
    (ξ : PairH ℝ X Qᶜ n →ₗ[ℝ] ℝ) {E : Set X} (hY : IsClosed Y) (hE : IsOpen E) (hYE : Y ⊆ E)
    (r : C(E, Y)) (hr : ∀ z, r (inclusionMap hYE z) = z) {φ : AbsH ℝ Y d →ₗ[ℝ] ℝ}
    (hφ : ∀ x, φ x = ξ (pairPull (ContinuousMap.id X) (mapsTo_id_compl hYQ) n
      (gysin hY hE hYE r hn (pairPull (slice X (-4)) H.mapsTo_slice q U) x)))
    (hrad : ∀ (Λ : AbsH ℝ Y d →ₗ[ℝ] ℝ) (b : AbsH ℝ Y m), b ∈ (cupForm hmd φ).radical →
      ∀ a, Λ (cohomologyCup hmd a b) = 0 ∧ Λ (cohomologyCup hmd b a) = 0) :
    cupIndex hmd φ = 0 := by
  obtain ⟨z, hz⟩ := exists_endClass (k := ℝ) o rfl H.core H.exists_push (m := d) hG
  let i : C(((H.core : Set Z)ᶜ : Set Z), Z) := inclMap _
  let j : C(Y, Z) := i.comp H.endMap
  let Λ : AbsH ℝ Y d →ₗ[ℝ] ℝ := evalInt z ∘ₗ absPull H.endProj d
  -- the classes of the submanifold
  obtain ⟨E', hE', hZE, r', -, hr'⟩ := exists_retraction (G := G) H.isClosed isOpen_univ
    (subset_univ _)
  have hext (w : AbsH ℝ Z d) : φ (absPull j d w) = 0 := by
    have h₁ := ((isGysin_gysin H.isClosed hE' hZE r' hr' hn U w).comp (slice X (-4))
      H.mapsTo_slice j (fun y => rfl)).eq_gysin hY hE hYE r hr
    have h₂ : MapsTo (slice X (-4)) Qᶜ Zᶜ := fun x hx hx' => hx (hZQ _ hx')
    rw [hφ, ← h₁, pairPull_pairPull]
    exact (congrArg ξ (pairPull_slice_eq_zero hZQ ht₁ (-4) h₂ n _)).trans (map_zero ξ)
  refine quadIndex_eq_zero_of_orthogonal (L := LinearMap.range (absPull (k := ℝ) j m)) ?_
    ((cohomologyCup hmd).compr₂ Λ) ?_ fun b hb a => hrad Λ b hb a
  · rintro _ ⟨x, rfl⟩
    rw [cupForm_apply, ← absPull_cohomologyCup]
    exact hext _
  · intro a ha
    obtain ⟨c, hc⟩ := hz hmd (absPull H.endProj m a) fun b => by
      have h₁ := ha _ ⟨b, rfl⟩
      have h₂ : absPull i m b = absPull H.endProj m (absPull j m b) := by
        rw [← absPull_absPull, H.absPull_endProj_endMap]
      rw [h₂, ← absPull_cohomologyCup]
      exact h₁
    refine ⟨c, ?_⟩
    rw [← absPull_absPull, hc, H.absPull_endMap_endProj]

end TopComb.BaseBordism
