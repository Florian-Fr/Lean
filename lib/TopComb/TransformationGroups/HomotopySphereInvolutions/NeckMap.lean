module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TopComb.TransformationGroups.HomotopySphereInvolutions.PlaneMap
public import TopComb.TransformationGroups.SphereInvolutions.Graft

/-!
# Bending a manifold along a neck

Let `χ : X × ℝ → M` be an open embedding, for instance polar coordinates about a point of a closed
manifold. The map `N : M × ℝ → M × ℝ` is given by `N(χ(x, u), τ) = (χ(x, P₁(u, τ)), P₂(u, τ))`
with the map `P` of `TopComb.foldPlane`, and by `N(z, τ) = (z, 1 + τ)` outside `χ(X × (-∞, 1))`.
Together with its mirror image in the second coordinate it describes a collar of the boundary of
`(M ∖ D) × [-1, 1]`, where `D` is a disc about the point.

* `TopComb.neckMap`: the map `N`;
* `TopComb.isLocalDiffeomorphAt_neckMap`, `TopComb.neckMap_injOn`: it is an open embedding for
  positive `τ`, away from the point;
* `TopComb.neckMap_eq_mirror`: the points in which `N` and its mirror image agree;
* `TopComb.exists_neckMap_eq`, `TopComb.exists_neckMap_bound`: the image of `N`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

open scoped Manifold ContDiff

namespace TopComb

section Basic

variable {X M : Type*} {χ : X × ℝ → M}

/-- **Bending along a neck.** The map `(χ(x, u), τ) ↦ (χ(x, P₁(u, τ)), P₂(u, τ))` on the image of
`χ`, and `(z, τ) ↦ (z, 1 + τ)` elsewhere. -/
def neckMap (χ : X × ℝ → M) : M × ℝ → M × ℝ :=
  graft (Prod.map χ id)
    (fun q => (χ (q.1.1, (foldPlane (q.1.2, q.2)).1), (foldPlane (q.1.2, q.2)).2))
    fun p => (p.1, 1 + p.2)

variable (hχ : Injective χ)
include hχ

theorem neckMap_apply (x : X) (u τ : ℝ) : neckMap χ (χ (x, u), τ) =
    (χ (x, (foldPlane (u, τ)).1), (foldPlane (u, τ)).2) :=
  graft_apply (hχ.prodMap injective_id) ((x, u), τ)

theorem neckMap_of_notMem {z : M} (hz : z ∉ χ '' {q | q.2 < 1}) (τ : ℝ) :
    neckMap χ (z, τ) = (z, 1 + τ) := by
  refine graft_of_notMem_image (C := {q | q.1.2 < 1}) (hχ.prodMap injective_id) (fun q hq => ?_) ?_
  · simp only [foldPlane_of_one_le (not_lt.1 hq)]
    rfl
  · rintro ⟨q, hq, h⟩
    exact hz ⟨q.1, hq, congrArg Prod.fst h⟩

theorem fst_neckMap_mem_range {z : M} {τ : ℝ} : (neckMap χ (z, τ)).1 ∈ range χ ↔ z ∈ range χ := by
  constructor
  · intro h
    by_contra hz
    rw [neckMap_of_notMem hχ fun ⟨q, _, h⟩ => hz ⟨q, h⟩] at h
    exact hz h
  · rintro ⟨⟨x, u⟩, rfl⟩
    rw [neckMap_apply hχ]
    exact mem_range_self _

theorem fst_neckMap_ne {p z : M} (hp : p ∉ range χ) (hz : z ≠ p) (τ : ℝ) :
    (neckMap χ (z, τ)).1 ≠ p := by
  by_cases h : z ∈ range χ
  · exact fun h1 => hp (h1 ▸ (fst_neckMap_mem_range hχ).2 h)
  · rwa [neckMap_of_notMem hχ fun ⟨q, _, h1⟩ => h ⟨q, h1⟩]

/-- **The map `N` is injective** for positive `τ`. -/
theorem neckMap_injOn : InjOn (neckMap χ) {p | 0 < p.2} := by
  rintro ⟨z, τ⟩ hτ ⟨z', τ'⟩ hτ' h
  have h1 : z ∈ range χ ↔ z' ∈ range χ := by
    rw [← fst_neckMap_mem_range hχ (τ := τ), h, fst_neckMap_mem_range hχ]
  by_cases hz : z ∈ range χ
  · obtain ⟨⟨x', u'⟩, rfl⟩ := h1.1 hz
    obtain ⟨⟨x, u⟩, rfl⟩ := hz
    rw [neckMap_apply hχ, neckMap_apply hχ] at h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    obtain ⟨rfl, h4⟩ := Prod.mk.inj (hχ h2)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (foldPlane_injOn (x₁ := (u, τ)) (x₂ := (u', τ'))
      hτ hτ' (Prod.ext h4 h3))
    rfl
  · rw [neckMap_of_notMem hχ fun ⟨q, _, h⟩ => hz ⟨q, h⟩,
      neckMap_of_notMem hχ fun ⟨q, _, h⟩ => hz (h1.2 ⟨q, h⟩)] at h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    exact Prod.ext h2 (add_left_cancel h3)

/-- **Mirror images.** The point `N(z, τ)` is the mirror image of `N(z', τ')` in the second
coordinate only for `z = χ(x, u)`, `z' = χ(x, -u)` and `τ = τ'`. -/
theorem neckMap_eq_mirror {z z' : M} {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ') :
    neckMap χ (z, τ) = ((neckMap χ (z', τ')).1, -(neckMap χ (z', τ')).2) ↔
      τ = τ' ∧ ∃ x u, z = χ (x, u) ∧ z' = χ (x, -u) := by
  constructor
  · intro h
    have h1 : z ∈ range χ ↔ z' ∈ range χ := by
      rw [← fst_neckMap_mem_range hχ (τ := τ), h, fst_neckMap_mem_range hχ]
    by_cases hz : z ∈ range χ
    · obtain ⟨⟨x', u'⟩, rfl⟩ := h1.1 hz
      obtain ⟨⟨x, u⟩, rfl⟩ := hz
      rw [neckMap_apply hχ, neckMap_apply hχ] at h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h
      obtain ⟨rfl, h4⟩ := Prod.mk.inj (hχ h2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (foldPlane_injOn (x₁ := (u, τ)) (x₂ := (-u', τ')) hτ hτ'
        ((Prod.ext (x := foldPlane (u, τ))
          (y := ((foldPlane (u', τ')).1, -(foldPlane (u', τ')).2)) h4 h3).trans
          (foldPlane_neg u' τ').symm))
      exact ⟨rfl, x, -u', rfl, by rw [neg_neg]⟩
    · rw [neckMap_of_notMem hχ fun ⟨q, _, h⟩ => hz ⟨q, h⟩,
        neckMap_of_notMem hχ fun ⟨q, _, h⟩ => hz (h1.2 ⟨q, h⟩)] at h
      have h3 : 1 + τ = -(1 + τ') := (Prod.mk.inj h).2
      linarith
  · rintro ⟨rfl, x, u, rfl, rfl⟩
    rw [neckMap_apply hχ, neckMap_apply hχ, foldPlane_neg, neg_neg]

/-- **Equivariance** of `N` for an involution of `M` that is given on the neck by a map of `X`. -/
theorem neckMap_comm {T : M → M} (hT : Involutive T) {R : X → X}
    (hR : ∀ x u, T (χ (x, u)) = χ (R x, u)) (z : M) (τ : ℝ) :
    neckMap χ (T z, τ) = (T (neckMap χ (z, τ)).1, (neckMap χ (z, τ)).2) := by
  by_cases hz : z ∈ range χ
  · obtain ⟨⟨x, u⟩, rfl⟩ := hz
    rw [hR, neckMap_apply hχ, neckMap_apply hχ, hR]
  · rw [neckMap_of_notMem hχ fun ⟨q, _, h⟩ => hz ⟨q, h⟩, neckMap_of_notMem hχ]
    rintro ⟨q, _, h⟩
    refine hz ⟨(R q.1, q.2), ?_⟩
    rw [← hR, Prod.mk.eta, h, hT]

/-- **The image of `N`** together with its mirror image. -/
theorem exists_neckMap_eq {w : M} {h d : ℝ} (hd : 0 < d)
    (hw : 1 + d < |h| ∨ ∃ x u, u < -d ∧ w = χ (x, u)) :
    ∃ z τ, d < τ ∧ (neckMap χ (z, τ) = (w, h) ∨ neckMap χ (z, τ) = (w, -h)) := by
  by_cases h1 : w ∈ range χ
  · obtain ⟨⟨x, v⟩, rfl⟩ := h1
    have h2 : 1 + d < |h| ∨ v < -d := hw.imp_right fun ⟨x', u, hu, h3⟩ => by
      rwa [(Prod.mk.inj (hχ h3)).2]
    obtain ⟨u, τ, h3, h4⟩ := exists_foldPlane_eq hd h2
    exact ⟨χ (x, u), τ, h3, .inl (by rw [neckMap_apply hχ, h4])⟩
  · have h2 : 1 + d < |h| := hw.resolve_right fun ⟨x, u, _, h3⟩ => h1 ⟨_, h3.symm⟩
    refine ⟨w, |h| - 1, by linarith, ?_⟩
    rw [neckMap_of_notMem hχ fun ⟨q, _, h⟩ => h1 ⟨q, h⟩, add_sub_cancel]
    rcases abs_choice h with h3 | h3 <;> rw [h3]
    · exact .inl rfl
    · exact .inr rfl

/-- **The image of `N` for large `τ`** is contained in the set of the points `(w, h)` with
`|h| ≥ H` or `w ∈ χ(X × (-∞, -L])`. -/
theorem exists_neckMap_bound (H L : ℝ) : ∃ T, 0 < T ∧ ∀ z τ, T < τ →
    H ≤ |(neckMap χ (z, τ)).2| ∨ (neckMap χ (z, τ)).1 ∈ χ '' {q | q.2 ≤ -L} := by
  obtain ⟨T, hT, h⟩ := exists_foldPlane_bound H L
  refine ⟨max T H, lt_max_of_lt_left hT, fun z τ hτ => ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hτ
  by_cases hz : z ∈ range χ
  · obtain ⟨⟨x, u⟩, rfl⟩ := hz
    rw [neckMap_apply hχ]
    exact (h u τ h1).imp_right fun h3 => ⟨_, h3, rfl⟩
  · rw [neckMap_of_notMem hχ fun ⟨q, _, h⟩ => hz ⟨q, h⟩]
    left
    change H ≤ |1 + τ|
    rw [abs_of_pos (by linarith)]
    linarith

end Basic

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {χ : X × ℝ → M}

/-- **The map `N` is a local diffeomorphism** for positive `τ` at the points of the neck and at the
points outside the closure of `χ(X × (-∞, 1))`. -/
theorem isLocalDiffeomorphAt_neckMap (hχ : Injective χ)
    (hd : IsLocalDiffeomorph (IX.prod 𝓘(ℝ, ℝ)) I ∞ χ) {z : M} {τ : ℝ} (hτ : 0 < τ)
    (hz : z ∈ range χ ∨ z ∉ closure (χ '' {q | q.2 < 1})) :
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (neckMap χ) (z, τ) := by
  rcases hz with ⟨⟨x, u⟩, rfl⟩ | hz
  · let a := Diffeomorph.prodAssoc IX 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) X ℝ ℝ ∞
    have h1 : IsLocalDiffeomorphAt (IX.prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
        (IX.prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ∞ (Prod.map id foldPlane) (x, (u, τ)) :=
      ((Diffeomorph.refl IX X ∞).isLocalDiffeomorph x).prodMap (isLocalDiffeomorphAt_foldPlane hτ)
    have h2 := ((a.isLocalDiffeomorph ((x, u), τ)).comp (hg := h1)).comp
      (hg := a.symm.isLocalDiffeomorph _)
    have h3 := h2.comp (hg := (hd _).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _))
    refine IsLocalDiffeomorphAt.of_comp_right (e := Prod.map χ id) (x := ((x, u), τ)) ?_
      ((hd _).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph τ))
    exact isLocalDiffeomorphAt_congr h3
      (.of_forall fun q => neckMap_apply hχ q.1.1 q.1.2 q.2)
  · let g : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
      ⟨Equiv.addLeft 1, (contDiff_const.add contDiff_id).contMDiff,
        (contDiff_const.add contDiff_id).contMDiff⟩
    refine isLocalDiffeomorphAt_congr (((Diffeomorph.refl I M ∞).isLocalDiffeomorph z).prodMap
      (g.isLocalDiffeomorph τ)) ?_
    filter_upwards [continuous_fst.continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds hz)] with q hq
    exact neckMap_of_notMem hχ (fun h => hq (subset_closure h)) q.2

end TopComb
