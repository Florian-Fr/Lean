module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.WedgeAxiom
public import TopComb.EquivariantHomotopy.LocalizationFamilies.EulerTorsion
public import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair
public import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointBijection
public import TopComb.EquivariantHomotopy.FamilyHomology.UnionModels

/-!
# Excision for homology with families

Let `(E₁, E₂)` be a pair of classifying spaces for the families `𝔉₂ ⊆ 𝔉₁` of subgroups of a
topological group `G`, let `X` be a `G`-space and `B ⊆ X` a closed `G`-cofibration such that the
complement of `B` is, away from `B`, `𝔉₂`-numerable (`TopComb.IsFamilyExcisive`). Then the inclusion
`B ⊆ X` induces isomorphisms

`h_*[𝔉₁, 𝔉₂](B) → h_*[𝔉₁, 𝔉₂](X)`

for homology theories on pairs (`TopComb.GHomologyTheory.bijective_relative_of_isFamilyExcisive`)
and for stable theories on pointed spaces
(`TopComb.StableHomologyTheory.bijective_map_smashHom_of_isFamilyExcisive`). This is the excision
isomorphism of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.12), p. 195, and
III.(3.15), Exercise 5, p. 197, for the subspace `X^𝔉` of the points whose isotropy group does not
belong to `𝔉`.

The proof is a deformation: outside of a neighbourhood of `B` there are a `G`-map `x ↦ u(x)` to
`E₂` and a homotopy in `E₁` from `e` to `u(x)`; near `B` one uses the deformation of a neighbourhood
of `B` into `B` (`TopComb.IsFamilyExcisive.exists_homotopy`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

universe u v w

namespace TopComb

/-! ### Deformations relative to the subspace -/

section Excisive

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A `G`-subspace `B` of `X` is **excisive for the family `𝔉`** if there are an invariant
continuous function `u` on `X` with `u = 0` on `B` and a homotopy `R_t : X → X` relative to `B`
through `G`-maps with `R_0 = id`, such that `R_1(x) ∈ B` whenever `u(x) < 1`, and the space `{u ≥
1/2}` is `𝔉`-numerable. -/
def IsFamilyExcisive (𝔉 : Set (Subgroup G)) {X : Type u} [TopologicalSpace X] [MulAction G X]
    (B : SubMulAction G X) : Prop :=
  ∃ (u : C(X, ℝ)) (R : C(I × X, X)), (∀ (g : G) x, u (g • x) = u x) ∧ (∀ x ∈ B, u x = 0) ∧
    (∀ t (g : G) x, R (t, g • x) = g • R (t, x)) ∧ (∀ x, R (0, x) = x) ∧
    (∀ t, ∀ x ∈ B, R (t, x) = x) ∧ (∀ x, u x < 1 → R (1, x) ∈ B) ∧
    ∃ P : SubMulAction G X, (∀ x, x ∈ P ↔ 1 / 2 ≤ u x) ∧ IsFamilyNumerable 𝔉 P

/-- **A criterion.** A closed `G`-cofibration `B ⊆ X` is excisive for `𝔉` if there is, for each
invariant continuous function `u` which vanishes on `B`, an `𝔉`-numeration of `{u ≥ 1/2}`. -/
theorem IsGCofibration.isFamilyExcisive {𝔉 : Set (Subgroup G)} {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] {B : SubMulAction G X}
    (hB : IsGCofibration G (B : Set X))
    (h : ∀ P : SubMulAction G X, IsClosed (P : Set X) → Disjoint (P : Set X) B →
      IsFamilyNumerable 𝔉 P) : IsFamilyExcisive 𝔉 B := by
  obtain ⟨u, R, hu, -, hu0, hRG, hR0, hRB, hR1⟩ := hB.exists_strong_halo
  let P : SubMulAction G X :=
    { carrier := {x | 1 / 2 ≤ u x}
      smul_mem' := fun g x (hx : 1 / 2 ≤ u x) ↦ show 1 / 2 ≤ u (g • x) by rwa [hu] }
  refine ⟨u, R, hu, hu0, hRG, hR0, hRB, hR1, P, fun _ ↦ .rfl,
    h P (isClosed_le continuous_const u.continuous) (disjoint_left.2 fun x hx hxB ↦ ?_)⟩
  have hx : 1 / 2 ≤ u x := hx
  rw [hu0 x hxB] at hx
  norm_num at hx

/-- If the complement of the closed `G`-cofibration `B ⊆ X` is `𝔉`-numerable, then `B` is excisive
for `𝔉`. -/
theorem IsGCofibration.isFamilyExcisive_of_compl {𝔉 : Set (Subgroup G)} {X : Type u}
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {B U : SubMulAction G X}
    (hB : IsGCofibration G (B : Set X)) (hU : ∀ x ∉ B, x ∈ U) (h : IsFamilyNumerable 𝔉 U) :
    IsFamilyExcisive 𝔉 B :=
  hB.isFamilyExcisive fun _ _ hP ↦ h.comap
    ⟨⟨fun x ↦ ⟨x, hU x (disjoint_left.1 hP x.2)⟩, continuous_subtype_val.subtype_mk _⟩,
      fun _ _ ↦ rfl⟩

/-- **The homotopy of the excision theorem.** Let `(E₁, E₂)` be a pair of classifying spaces for
`𝔉₁` and `𝔉₂`, and let `B ⊆ X` be excisive for `𝔉₂`, with the function `u` and the homotopy `R`.
There is a homotopy `Φ_t : E₁ × X → E₁` through `G`-maps with `Φ_0(e, x) = e` and
`Φ_t(E₂ × X) ⊆ E₂`, such that for each `(e, x)` with `u(x) ≥ 3/4` one has `Φ_1(e, x) ∈ E₂`. -/
theorem IsFamilyPair.exists_excision_homotopy {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
    (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] (u : C(X, ℝ)) (hu : ∀ (g : G) x, u (g • x) = u x) (P : SubMulAction G X)
    (hP : ∀ x, x ∈ P ↔ 1 / 2 ≤ u x) (hPn : IsFamilyNumerable 𝔉₂ P) :
    ∃ Φ : C(I × (E.carrier × X), E.carrier), (∀ p, Φ (0, p) = p.1) ∧
      (∀ t (g : G) p, Φ (t, g • p) = g • Φ (t, p)) ∧ (∀ t p, p.1 ∈ E.sub → Φ (t, p) ∈ E.sub) ∧
      ∀ p, 3 / 4 ≤ u p.2 → Φ (1, p) ∈ E.sub := by
  let D : GTopPair G :=
    { carrier := E.carrier × P
      sub := { carrier := {p | p.1 ∈ E.sub}, smul_mem' := fun g _ hp ↦ E.sub.smul_mem g hp } }
  obtain ⟨f⟩ := hE.sub.nonempty_map hPn
  let f₀ : D ⟶ E := ⟨⟨⟨fun p ↦ p.1, continuous_fst⟩, fun _ _ ↦ rfl⟩, fun _ hp ↦ hp⟩
  let f₁ : D ⟶ E := ⟨⟨⟨fun p ↦ (f p.2).1, continuous_subtype_val.comp
    (f.continuous.comp continuous_snd)⟩, fun g p ↦ congrArg Subtype.val (f.map_smul g p.2)⟩,
      fun p _ ↦ (f p.2).2⟩
  have hD : IsGHaloRetract D.sub := by
    obtain ⟨w, R, hw, hw0, hRG, hR0, hRA, hR1⟩ := hE.halo
    exact ⟨⟨fun p : E.carrier × P ↦ w p.1, by fun_prop⟩,
      ⟨fun p : I × (E.carrier × P) ↦ (R (p.1, p.2.1), p.2.2), by fun_prop⟩,
      fun g p ↦ hw g p.1, fun p hp ↦ hw0 p.1 hp, fun t g p ↦ Prod.ext (hRG t g p.1) rfl,
      fun p ↦ Prod.ext (hR0 p.1) rfl, fun t p hp ↦ hRA t p.1 hp, fun p hp ↦ hR1 p.1 hp⟩
  obtain ⟨K, hK0, hK1, hKG, hKs⟩ := hE.gHomotopic hD f₀ f₁
  -- the homotopy `K` is used with the parameter `t λ(u(x))`, where `λ = 0` on `[0, 1/2]`
  let l : ℝ → I := fun s ↦ projIcc 0 1 zero_le_one (4 * s - 2)
  have hl : Continuous l := continuous_projIcc.comp (by fun_prop)
  have hl0 : ∀ s, s ≤ 1 / 2 → l s = 0 := fun s hs ↦ projIcc_of_le_left _ (by linarith)
  have hl1 : ∀ s, 3 / 4 ≤ s → l s = 1 := fun s hs ↦ projIcc_of_right_le _ (by linarith)
  obtain ⟨Φ, h1, h2⟩ := exists_continuousMap_glue_closed (Z := I × (E.carrier × X))
    (p := fun z ↦ u z.2.2 ≤ 1 / 2) (q := fun z ↦ 1 / 2 ≤ u z.2.2)
    (isClosed_le (by fun_prop) continuous_const) (isClosed_le continuous_const (by fun_prop))
    (fun z ↦ le_total _ _) (fun z _ ↦ z.2.1)
    (fun z hz ↦ K (z.1 * l (u z.2.2), (z.2.1, ⟨z.2.2, (hP _).2 hz⟩)))
    (by fun_prop) (K.continuous.comp ((by fun_prop : Continuous fun z :
      {z : I × (E.carrier × X) // 1 / 2 ≤ u z.2.2} ↦ z.1.1 * l (u z.1.2.2)).prodMk
        ((by fun_prop : Continuous fun z : {z : I × (E.carrier × X) // 1 / 2 ≤ u z.2.2} ↦
          z.1.2.1).prodMk ((by fun_prop : Continuous fun z :
            {z : I × (E.carrier × X) // 1 / 2 ≤ u z.2.2} ↦ z.1.2.2).subtype_mk _))))
    (fun z h h' ↦ by
      rw [hl0 _ h, mul_zero]
      exact (hK0 (z.2.1, ⟨z.2.2, (hP _).2 h'⟩)).symm)
  refine ⟨Φ, fun p ↦ ?_, fun t g p ↦ ?_, fun t p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rcases le_total (u p.2) (1 / 2) with h | h
    · exact h1 (0, p) h
    · rw [h2 (0, p) h, zero_mul]
      exact hK0 _
  · rcases le_total (u p.2) (1 / 2) with h | h
    · rw [h1 (t, p) h, h1 (t, g • p) (show u (g • p.2) ≤ 1 / 2 by rwa [hu])]
      rfl
    · rw [h2 (t, p) h, h2 (t, g • p) (show 1 / 2 ≤ u (g • p.2) by rwa [hu]), ← hKG]
      exact congrArg (fun s ↦ K (t * l s, g • ((p.1, ⟨p.2, (hP _).2 h⟩) : E.carrier × P)))
        (hu g p.2)
  · rcases le_total (u p.2) (1 / 2) with h | h
    · rwa [h1 (t, p) h]
    · rw [h2 (t, p) h]
      exact hKs _ _ hp
  · have h : 1 / 2 ≤ u p.2 := le_trans (by norm_num) hp
    rw [h2 (1, p) h, hl1 _ hp, one_mul, hK1]
    exact (f _).2

end Excisive

/-! ### Homology theories on pairs -/

namespace GHomologyTheory

open GTopPair

variable {G : Type u} [Group G] [TopologicalSpace G] (h : GHomologyTheory.{v} G)
  {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

/-- For an excisive pair the groups `h_q[𝔉₁, 𝔉₂](X, B)` are zero. -/
theorem subsingleton_prodPair_of_isFamilyExcisive (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) (P : GTopPair G)
    (hP : IsFamilyExcisive 𝔉₂ P.sub) (q : ℤ) : Subsingleton ((h.h q).obj (prodPair E P)) := by
  obtain ⟨u, R, hu, hu0, hRG, hR0, hRB, hR1, Q, hQ, hQn⟩ := hP
  obtain ⟨Φ, hΦ0, hΦG, hΦs, hΦ1⟩ := hE.exists_excision_homotopy u hu Q hQ hQn
  have hsub : ∀ p : E.carrier × P.carrier, (Φ (1, p), R (1, p.2)) ∈ prodSub E P := fun p ↦ by
    rcases lt_or_ge (u p.2) 1 with h | h
    · exact .inr (hR1 _ h)
    · exact .inl (hΦ1 p (le_trans (by norm_num) h))
  -- the pair `(Y, Y)` for the subspace `Y = E₁ × B ∪ E₂ × X`
  let Y : GTopPair G := { carrier := prodSub E P, sub := ⊤ }
  let r : prodPair E P ⟶ Y := ⟨⟨⟨fun p ↦ ⟨(Φ (1, p), R (1, p.2)), hsub p⟩,
    Continuous.subtype_mk (by fun_prop) _⟩, fun g p ↦ Subtype.ext (Prod.ext (hΦG 1 g p)
      (hRG 1 g p.2))⟩, fun _ _ ↦ trivial⟩
  let i : Y ⟶ prodPair E P :=
    ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩, fun y _ ↦ y.2⟩
  have h1 : GHomotopic (r ≫ i) (𝟙 _) := GHomotopic.symm
    ⟨⟨fun z ↦ (Φ z, R (z.1, z.2.2)), by fun_prop⟩, fun p ↦ Prod.ext (hΦ0 p) (hR0 p.2), fun _ ↦ rfl,
      fun t g p ↦ Prod.ext (hΦG t g p) (hRG t g p.2), fun t p hp ↦ hp.imp (hΦs t p) fun h ↦
        show R (t, p.2) ∈ P.sub by rwa [hRB t _ h]⟩
  have := h.subsingleton_of_sub_eq_top Y (fun _ ↦ trivial) q
  exact subsingleton_of_forall_eq 0 fun z ↦ by
    rw [← h.map_map_of_gHomotopic q h1 z, Subsingleton.elim (h.map q r z) 0, map_zero]

/-- If all groups `h_q(X, A)` of a pair are zero, then the maps `h_q(A) → h_q(X)` are
isomorphisms. -/
theorem bijective_map_fromSub_of_subsingleton (P : GTopPair G)
    (hP : ∀ q, Subsingleton ((h.h q).obj P)) (q : ℤ) :
    Function.Bijective (h.map q (GTopPair.fromSub P)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (h.exact_d_map q P z).1 hz
    rw [(hP (q + 1)).elim w 0, map_zero]
  · exact (h.exact_map_map q P z).1 ((hP q).elim _ _)

/-- **Excision for homology with families.** Let `(E₁, E₂)` be a pair of classifying spaces for the
families `𝔉₁` and `𝔉₂`, and let `B ⊆ X` be excisive for `𝔉₂`. Then the inclusion induces
isomorphisms `h_q[𝔉₁, 𝔉₂](B) ≅ h_q[𝔉₁, 𝔉₂](X)`. -/
theorem bijective_relative_of_isFamilyExcisive (hE : IsFamilyPair 𝔉₁ 𝔉₂ E) (P : GTopPair G)
    (hP : IsFamilyExcisive 𝔉₂ P.sub) (q : ℤ) :
    Function.Bijective ((h.relative E hE.halo).map q (GTopPair.fromSub P)) :=
  (h.relative E hE.halo).bijective_map_fromSub_of_subsingleton P
    (h.subsingleton_prodPair_of_isFamilyExcisive hE P hP) q

end GHomologyTheory

/-! ### Stable theories -/

section Pointed

open PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}

/-- **The inclusion `E ∧ B → E ∧ X` is a pointed `G`-homotopy equivalence**, if `B ⊆ X` contains the
base point and is excisive for `𝔉₂`. -/
theorem IsFamilyPair.exists_inverse_relSmash_subIncl (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (X : PointedGSpace.{u} G) [ContinuousSMul G X] (B : SubMulAction G X) (hB : X.pt ∈ B)
    (h : IsFamilyExcisive 𝔉₂ B) :
    ∃ r : relSmash E X ⟶ relSmash E (X.sub B hB),
      Homotopic (RelSmash.map (𝟙 E) (X.subIncl B hB) ≫ r) (𝟙 _) ∧
        Homotopic (r ≫ RelSmash.map (𝟙 E) (X.subIncl B hB)) (𝟙 _) := by
  obtain ⟨u, R, hu, hu0, hRG, hR0, hRB, hR1, Q, hQ, hQn⟩ := h
  obtain ⟨Φ, hΦ0, hΦG, hΦs, hΦ1⟩ := hE.exists_excision_homotopy u hu Q hQ hQn
  classical
  let F : E.carrier → X → relSmash E (X.sub B hB) := fun e x ↦
    if hx : R (1, x) ∈ B then RelSmash.mk E (X.sub B hB) (Φ (1, (e, x))) ⟨R (1, x), hx⟩
      else (relSmash E (X.sub B hB)).pt
  have hF : ∀ e x (hx : R (1, x) ∈ B),
      F e x = RelSmash.mk E (X.sub B hB) (Φ (1, (e, x))) ⟨R (1, x), hx⟩ :=
    fun e x hx ↦ dite_eq_left hx
  have hF' : ∀ e x, 3 / 4 ≤ u x → F e x = (relSmash E (X.sub B hB)).pt := fun e x hx ↦ by
    by_cases h : R (1, x) ∈ B
    · exact (hF e x h).trans (RelSmash.mk_of_mem (hΦ1 (e, x) hx) _)
    · exact dite_eq_right h
  have hFc : Continuous fun p : E.carrier × X ↦ F p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    rcases lt_or_ge (u p.2) 1 with hp | hp
    · have hO : IsOpen {p : E.carrier × X | u p.2 < 1} :=
        isOpen_lt (by fun_prop) continuous_const
      refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, hp⟩)).1 ?_
      have h1 : Continuous fun p : {p : E.carrier × X | u p.2 < 1} ↦
          RelSmash.mk E (X.sub B hB) (Φ (1, p.1)) ⟨R (1, p.1.2), hR1 _ p.2⟩ :=
        (by fun_prop : Continuous fun p : {p : E.carrier × X | u p.2 < 1} ↦
          Φ (1, p.1)).relSmash_mk ((by fun_prop : Continuous fun p :
            {p : E.carrier × X | u p.2 < 1} ↦ R (1, p.1.2)).subtype_mk _)
      exact (h1.congr fun p ↦ (hF p.1.1 p.1.2 (hR1 _ p.2)).symm).continuousAt
    · have hO : {p : E.carrier × X | 3 / 4 < u p.2} ∈ 𝓝 p :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds (lt_of_lt_of_le (by norm_num) hp)
      refine (continuousAt_const (y := (relSmash E (X.sub B hB)).pt)).congr ?_
      filter_upwards [hO] with q hq
      exact (hF' q.1 q.2 (le_of_lt hq)).symm
  have hFG : ∀ (g : G) e x, F (g • e) (g • x) = g • F e x := fun g e x ↦ by
    by_cases h : R (1, x) ∈ B
    · have h' : R (1, g • x) ∈ B := hRG 1 g x ▸ B.smul_mem g h
      refine (hF _ _ h').trans (Eq.trans ?_ (congrArg (g • ·) (hF _ _ h)).symm)
      exact congrArg₂ (RelSmash.mk E (X.sub B hB)) (hΦG 1 g (e, x)) (Subtype.ext (hRG 1 g x))
    · have h' : R (1, g • x) ∉ B := fun h' ↦ h (by
        rw [hRG] at h'
        have h3 := B.smul_mem g⁻¹ h'
        rwa [inv_smul_smul] at h3)
      exact (dite_eq_right h').trans ((congrArg (g • ·) (dite_eq_right h)).trans
        ((relSmash E (X.sub B hB)).smul_pt g)).symm
  have hFE : ∀ e ∈ E.sub, ∀ x, F e x = (relSmash E (X.sub B hB)).pt := fun e he x ↦ by
    by_cases h : R (1, x) ∈ B
    · exact (hF e x h).trans (RelSmash.mk_of_mem (hΦs 1 (e, x) he) _)
    · exact dite_eq_right h
  have hRpt : ∀ t, R (t, X.pt) = X.pt := fun t ↦ hRB t _ hB
  have hFx : ∀ e, F e X.pt = (relSmash E (X.sub B hB)).pt := fun e ↦ by
    have h : R (1, X.pt) ∈ B := by rwa [hRpt]
    refine (hF e _ h).trans ?_
    exact (congrArg (RelSmash.mk E (X.sub B hB) _) (Subtype.ext (hRpt 1))).trans (RelSmash.mk_pt _)
  let r : relSmash E X ⟶ relSmash E (X.sub B hB) := RelSmash.desc F hFc hFG hFE hFx
  refine ⟨r, Homotopic.symm ?_, Homotopic.symm ?_⟩
  · refine RelSmash.homotopic_of (fun t e b ↦ RelSmash.mk E (X.sub B hB) (Φ (t, (e, b.1))) b)
      ?_ (fun g t e b ↦ ?_) (fun t e he b ↦ RelSmash.mk_of_mem (hΦs t (e, b.1) he) _)
      (fun t e ↦ RelSmash.mk_pt _) (fun e b ↦ ?_) fun e b ↦ ?_
    · refine (Φ.continuous.comp ?_).relSmash_mk (by fun_prop)
      exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    · exact congrArg (RelSmash.mk E (X.sub B hB) · (g • b)) (hΦG t g (e, b.1))
    · exact congrArg (RelSmash.mk E (X.sub B hB) · b) (hΦ0 (e, b.1))
    · have h : R (1, b.1) ∈ B := by
        rw [hRB 1 _ b.2]
        exact b.2
      exact ((hF e b.1 h).trans (congrArg (RelSmash.mk E (X.sub B hB) _)
        (Subtype.ext (hRB 1 _ b.2)))).symm
  · refine RelSmash.homotopic_of (fun t e x ↦ RelSmash.mk E X (Φ (t, (e, x))) (R (t, x)))
      ((Φ.continuous).relSmash_mk (by fun_prop)) (fun g t e x ↦ ?_)
      (fun t e he x ↦ RelSmash.mk_of_mem (hΦs t (e, x) he) _)
      (fun t e ↦ (congrArg (RelSmash.mk E X _) (hRpt t)).trans (RelSmash.mk_pt _)) (fun e x ↦ ?_)
      fun e x ↦ ?_
    · rw [RelSmash.smul_mk]
      exact congrArg₂ (RelSmash.mk E X) (hΦG t g (e, x)) (hRG t g x)
    · exact congrArg₂ (RelSmash.mk E X) (hΦ0 (e, x)) (hR0 x)
    · change _ = (map (RelSmash.map (𝟙 E) (X.subIncl B hB))).1 (F e x)
      by_cases h : R (1, x) ∈ B
      · rw [hF e x h]
        rfl
      · have h1 : 3 / 4 ≤ u x := by
          by_contra h'
          exact h (hR1 x (by linarith [not_le.1 h']))
        rw [hF' e x h1, RelSmash.mk_of_mem (hΦ1 (e, x) h1)]
        exact (map (RelSmash.map (𝟙 E) (X.subIncl B hB))).2.symm

namespace StableHomologyTheory

variable [Finite G] {C : ObjectProperty (PointedGSpace.{u} G)} {A : Type*} [AddCommGroup A]
  {T : StableHomologyTheory.{u, u, w} C A} (hC : IsFamilyStable C)

/-- The morphism `E ∧ X → E ∧ Y` given by a morphism `X → Y`. -/
abbrev smashHom (hcof : IsGCofibration G (E.sub : Set E.carrier)) {X Y : C.FullSubcategory}
    (f : X ⟶ Y) : hC.smashObj E hcof X ⟶ hC.smashObj E hcof Y :=
  ObjectProperty.homMk (RelSmash.map (𝟙 E) f.hom)

/-- **Excision for homology with families, stable theories.** Let `(E₁, E₂)` be a pair of
classifying spaces for the families `𝔉₁` and `𝔉₂`, and let `B ⊆ X` be a subspace which contains the
base point and is excisive for `𝔉₂`. Then the inclusion induces isomorphisms
`h_a[𝔉₁, 𝔉₂](B) ≅ h_a[𝔉₁, 𝔉₂](X)`. -/
theorem bijective_map_smashHom_of_isFamilyExcisive
    (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
    (X : C.FullSubcategory) [ContinuousSMul G X.obj] (B : SubMulAction G X.obj) (hB : X.obj.pt ∈ B)
    (hBC : C (X.obj.sub B hB)) (h : IsFamilyExcisive 𝔉₂ B) (a : A) :
    Function.Bijective ((T.h a).map (smashHom hC hcof (subHom X B hB hBC))) := by
  obtain ⟨r, h1, h2⟩ := hE.exists_inverse_relSmash_subIncl X.obj B hB h
  refine Function.bijective_iff_has_inverse.2 ⟨(T.h a).map (ObjectProperty.homMk r), fun x ↦ ?_,
    fun x ↦ ?_⟩
  · rw [← map_comp_apply, T.homotopy_invariance a _ (𝟙 _) h1, map_id_apply]
  · rw [← map_comp_apply, T.homotopy_invariance a _ (𝟙 _) h2, map_id_apply]

end StableHomologyTheory

end Pointed

end TopComb
