module

public import TopComb.Manifold.Surface.A2Complex

/-!
# Attaching a disc to a polygon complex: the handle operations

The 0-, 1- and 2-handles of a handle decomposition of a surface are discs attached along parts of
their boundary: a 0-handle along nothing, a 1-handle (a square) along two opposite sides, a
2-handle along its whole boundary circle. For polygon complexes all three are one operation,
`PolyComplex.GlueData.toComplex`: a new disc with `m` edges, some of which are glued to free edges
of the complex `P` (each to a different one, with an orientation flag), the others free.

The new complex is the adjunction space: `GlueData.glueHomeomorph` is a homeomorphism from the
quotient of `P.Space ⊕ Disk` by the identifications of the glued edges of the new disc with the
corresponding free edges of `P` onto the space of the new complex, which restricts to the
quotient maps on both summands (`glueHomeomorph_inl`, `glueHomeomorph_inr`).

## Main definitions and results

* `TopComb.Surface.PolyComplex.GlueData`: the data of the attached disc.
* `TopComb.Surface.PolyComplex.GlueData.Rel`: the identifications on `P.Space ⊕ Disk`.
* `TopComb.Surface.PolyComplex.GlueData.toComplex`: the complex with the new disc.
* `TopComb.Surface.PolyComplex.GlueData.glueHomeomorph`: the adjunction space is the space of the
  new complex.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

namespace TopComb.Surface

/-- A quotient by a relation that relates nothing is homeomorphic to the space itself (the
adjunction space of a 0-handle). -/
def quotHomeomorphOfNoRel {X : Type*} [TopologicalSpace X] {r : X → X → Prop}
    (h : ∀ a b, ¬ r a b) : Quot r ≃ₜ X :=
  homeomorphOfFibers (Quot.mk r) id isQuotientMap_quot_mk IsQuotientMap.id (by
    intro x x'
    rw [quot_mk_eq_iff]
    constructor
    · intro hx
      induction hx with
      | rel a b hab => exact absurd hab (h a b)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · rintro rfl; exact .refl _)

theorem quotHomeomorphOfNoRel_mk {X : Type*} [TopologicalSpace X] {r : X → X → Prop}
    (h : ∀ a b, ¬ r a b) (x : X) : quotHomeomorphOfNoRel h (Quot.mk r x) = x :=
  homeomorphOfFibers_apply _ _ _ _ _ x

namespace PolyComplex

/-- The data of a disc attached to a polygon complex `P`: the new disc has `m ≥ 1` edges; edge
`k < m` is glued to the free edge `att k = some f` of `P` (reversing the direction iff `flag k`)
or stays free (`att k = none`); different edges are glued to different free edges. -/
structure GlueData (P : PolyComplex) where
  /-- The number of edges of the new disc. -/
  m : ℕ
  m_pos : 0 < m
  /-- The free edge of `P` to which an edge of the new disc is glued. -/
  att : ℕ → Option (P.ι × ℕ)
  /-- Whether the gluing reverses the direction. -/
  flag : ℕ → Bool
  att_free : ∀ k < m, ∀ f, att k = some f → P.IsEdge f ∧ P.pair f = f
  att_inj : ∀ k < m, ∀ k' < m, ∀ f, att k = some f → att k' = some f → k = k'

namespace GlueData

variable {P : PolyComplex} (G : GlueData P)

/-- The identifications of the adjunction space on `P.Space ⊕ Disk`: the point at parameter `τ` of
edge `k` of the new disc with the point at parameter `flipParam (flag k) τ` of the free edge
`att k` of `P`. -/
def Rel (u v : P.Space ⊕ Disk) : Prop :=
  ∃ k < G.m, ∃ f, G.att k = some f ∧ ∃ τ ∈ Icc (0 : ℝ) 1,
    u = .inr (edgeDisk G.m k τ) ∧ v = .inl (P.proj (P.point f (flipParam (G.flag k) τ)))

open Classical in
/-- The edge of the new disc glued to the edge `f` of `P`, if any. -/
def src (f : P.ι × ℕ) : Option ℕ :=
  if h : ∃ k, k < G.m ∧ G.att k = some f then some h.choose else none

theorem src_eq_some_iff {f : P.ι × ℕ} {k : ℕ} :
    G.src f = some k ↔ k < G.m ∧ G.att k = some f := by
  unfold src
  split_ifs with h
  · constructor
    · rintro ⟨⟩; exact h.choose_spec
    · rintro ⟨hk, hf⟩
      rw [G.att_inj _ h.choose_spec.1 _ hk _ h.choose_spec.2 hf]
  · simp only [false_iff]
    exact fun h' => h ⟨k, h'⟩

theorem src_eq_none_iff {f : P.ι × ℕ} : G.src f = none ↔ ∀ k < G.m, G.att k ≠ some f := by
  constructor
  · intro h k hk hf
    have := (G.src_eq_some_iff (k := k)).2 ⟨hk, hf⟩
    rw [h] at this; cases this
  · intro h
    cases hs : G.src f with
    | none => rfl
    | some k =>
      obtain ⟨hk, hf⟩ := G.src_eq_some_iff.1 hs
      exact absurd hf (h k hk)

/-- The numbers of edges of the new complex: the new disc is `none`. -/
def e' : Option P.ι → ℕ := fun o => o.elim G.m P.e

/-- The pairing of the new complex. -/
def pair' : Option P.ι × ℕ → Option P.ι × ℕ
  | (none, k) => match G.att k with
    | some f => (some f.1, f.2)
    | none => (none, k)
  | (some j, k) => match G.src (j, k) with
    | some k' => (none, k')
    | none => (some (P.pair (j, k)).1, (P.pair (j, k)).2)

/-- The orientation flags of the new complex. -/
def inv' : Option P.ι × ℕ → Bool
  | (none, k) => G.flag k
  | (some j, k) => match G.src (j, k) with
    | some k' => G.flag k'
    | none => P.inv (j, k)

theorem pair'_none_of_att {k : ℕ} {f : P.ι × ℕ} (h : G.att k = some f) :
    G.pair' (none, k) = (some f.1, f.2) := by
  simp [pair', h]

theorem pair'_none_of_att_none {k : ℕ} (h : G.att k = none) : G.pair' (none, k) = (none, k) := by
  simp [pair', h]

theorem pair'_some_of_src {j : P.ι} {k k' : ℕ} (h : G.src (j, k) = some k') :
    G.pair' (some j, k) = (none, k') := by
  simp [pair', h]

theorem pair'_some_of_src_none {j : P.ι} {k : ℕ} (h : G.src (j, k) = none) :
    G.pair' (some j, k) = (some (P.pair (j, k)).1, (P.pair (j, k)).2) := by
  simp [pair', h]

theorem inv'_some_of_src {j : P.ι} {k k' : ℕ} (h : G.src (j, k) = some k') :
    G.inv' (some j, k) = G.flag k' := by
  simp [inv', h]

theorem inv'_some_of_src_none {j : P.ι} {k : ℕ} (h : G.src (j, k) = none) :
    G.inv' (some j, k) = P.inv (j, k) := by
  simp [inv', h]

/-- A paired edge of `P` is not glued to the new disc. -/
theorem src_eq_none_of_pair_ne {f : P.ι × ℕ} (hf : P.pair f ≠ f) : G.src f = none := by
  rw [G.src_eq_none_iff]
  intro k hk h
  exact hf (G.att_free k hk f h).2

/-- The complex `P` with the new disc attached; the new disc is `none`. -/
abbrev toComplex : PolyComplex where
  ι := Option P.ι
  e := G.e'
  e_pos o := by
    cases o with
    | none => exact G.m_pos
    | some j => exact P.e_pos j
  pair := G.pair'
  inv := G.inv'
  pair_lt := by
    rintro ⟨o, k⟩ hk
    cases o with
    | none =>
      change k < G.m at hk
      cases h : G.att k with
      | none => rw [G.pair'_none_of_att_none h]; exact hk
      | some f =>
        rw [G.pair'_none_of_att h]
        exact (G.att_free k hk f h).1
    | some j =>
      change k < P.e j at hk
      cases h : G.src (j, k) with
      | none => rw [G.pair'_some_of_src_none h]; exact P.pair_lt (j, k) hk
      | some k' =>
        rw [G.pair'_some_of_src h]
        exact (G.src_eq_some_iff.1 h).1
  pair_pair := by
    rintro ⟨o, k⟩ hk
    cases o with
    | none =>
      change k < G.m at hk
      cases h : G.att k with
      | none => rw [G.pair'_none_of_att_none h, G.pair'_none_of_att_none h]
      | some f =>
        rw [G.pair'_none_of_att h]
        have : G.src (f.1, f.2) = some k := G.src_eq_some_iff.2 ⟨hk, h⟩
        rw [G.pair'_some_of_src this]
    | some j =>
      change k < P.e j at hk
      cases h : G.src (j, k) with
      | none =>
        have hpp := P.pair_pair (j, k) hk
        obtain ⟨⟨j', k'⟩, hp⟩ : ∃ q, P.pair (j, k) = q := ⟨_, rfl⟩
        rw [G.pair'_some_of_src_none h, hp]
        rw [hp] at hpp
        have hs' : G.src (j', k') = none := by
          by_cases hfree : (j', k') = (j, k)
          · rw [hfree]; exact h
          · exact G.src_eq_none_of_pair_ne (by rw [hpp]; exact Ne.symm hfree)
        rw [G.pair'_some_of_src_none hs', hpp]
      | some k' =>
        rw [G.pair'_some_of_src h]
        obtain ⟨hk', ha⟩ := G.src_eq_some_iff.1 h
        rw [G.pair'_none_of_att ha]
  inv_pair := by
    rintro ⟨o, k⟩ hk
    cases o with
    | none =>
      change k < G.m at hk
      cases h : G.att k with
      | none => rw [G.pair'_none_of_att_none h]
      | some f =>
        rw [G.pair'_none_of_att h]
        have : G.src (f.1, f.2) = some k := G.src_eq_some_iff.2 ⟨hk, h⟩
        rw [G.inv'_some_of_src this]
        rfl
    | some j =>
      change k < P.e j at hk
      cases h : G.src (j, k) with
      | none =>
        have hpp := P.pair_pair (j, k) hk
        have hip := P.inv_pair (j, k) hk
        obtain ⟨⟨j', k'⟩, hp⟩ : ∃ q, P.pair (j, k) = q := ⟨_, rfl⟩
        rw [G.pair'_some_of_src_none h, G.inv'_some_of_src_none h, hp]
        rw [hp] at hpp hip
        have hs' : G.src (j', k') = none := by
          by_cases hfree : (j', k') = (j, k)
          · rw [hfree]; exact h
          · exact G.src_eq_none_of_pair_ne (by rw [hpp]; exact Ne.symm hfree)
        rw [G.inv'_some_of_src_none hs', hip]
      | some k' =>
        rw [G.pair'_some_of_src h, G.inv'_some_of_src h]
        rfl

/-- The discs of `P` inside the new complex. -/
def lift (a : P.Pt) : G.toComplex.Pt := ⟨some a.1, a.2⟩

/-- The discs of the new complex onto `P.Space ⊕ Disk`. -/
def split : G.toComplex.Pt → P.Space ⊕ Disk
  | ⟨some j, z⟩ => .inl (P.proj ⟨j, z⟩)
  | ⟨none, z⟩ => .inr z

@[simp]
theorem split_lift (a : P.Pt) : G.split (G.lift a) = .inl (P.proj a) := rfl

@[simp]
theorem split_none (z : Disk) : G.split ⟨none, z⟩ = .inr z := rfl

theorem continuous_split : Continuous G.split := by
  apply continuous_sigma
  intro o
  cases o with
  | none => exact continuous_inr
  | some j => exact continuous_inl.comp (P.continuous_proj.comp continuous_sigmaMk)

theorem continuous_lift : Continuous G.lift := by
  apply continuous_sigma
  intro j
  exact (continuous_sigmaMk : Continuous (Sigma.mk (β := fun _ : G.toComplex.ι => Disk) (some j)))

theorem surjective_split : Surjective G.split := by
  rintro (q | z)
  · obtain ⟨a, rfl⟩ := P.surjective_proj q
    exact ⟨G.lift a, rfl⟩
  · exact ⟨⟨none, z⟩, rfl⟩

theorem isQuotientMap_split : IsQuotientMap G.split := by
  refine ⟨isCoinducing_iff.2 fun U => ⟨fun hU => ?_, fun hU => hU.preimage G.continuous_split⟩,
    G.surjective_split⟩
  rw [isOpen_sum_iff]
  constructor
  · rw [← P.isQuotientMap_proj.isCoinducing.isOpen_preimage]
    exact hU.preimage G.continuous_lift
  · have : (Sum.inr ⁻¹' U : Set Disk) =
        (Sigma.mk (β := fun _ : G.toComplex.ι => Disk) none) ⁻¹' (G.split ⁻¹' U) := rfl
    rw [this]
    exact hU.preimage continuous_sigmaMk

/-- The gluings of `P`, lifted to the discs of the new complex. -/
def liftRel (a b : G.toComplex.Pt) : Prop :=
  ∃ a' b' : P.Pt, a = G.lift a' ∧ b = G.lift b' ∧ P.Rel a' b'

theorem split_eq_iff (x x' : G.toComplex.Pt) :
    G.split x = G.split x' ↔ Relation.EqvGen G.liftRel x x' := by
  constructor
  · intro h
    obtain ⟨o, z⟩ := x
    obtain ⟨o', z'⟩ := x'
    cases o with
    | none =>
      cases o' with
      | none =>
        have h' : z = z' := Sum.inr_injective h
        subst h'; exact .refl _
      | some j' => cases h
    | some j =>
      cases o' with
      | none => cases h
      | some j' =>
        have h' : P.proj ⟨j, z⟩ = P.proj ⟨j', z'⟩ := Sum.inl_injective h
        exact eqvGen_map G.lift (fun a b hab => .rel _ _ ⟨a, b, rfl, rfl, hab⟩)
          ((P.proj_eq_proj_iff).1 h')
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨a', b', rfl, rfl, hab⟩ := hab
      exact congrArg Sum.inl (Quot.sound hab : P.proj a' = P.proj b')
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem toComplex_point_some (y : P.ι × ℕ) (τ : ℝ) :
    G.toComplex.point (some y.1, y.2) τ = G.lift (P.point y τ) := rfl

theorem liftRel_le {a b : G.toComplex.Pt} (h : G.liftRel a b) :
    Relation.EqvGen G.toComplex.Rel a b := by
  obtain ⟨_, _, rfl, rfl, y, hy, hne, τ, hτ, rfl, rfl⟩ := h
  have hs := G.src_eq_none_of_pair_ne hne
  refine .rel _ _ ⟨(some y.1, y.2), hy, ?_, τ, hτ, rfl, ?_⟩
  · change G.pair' (some y.1, y.2) ≠ (some y.1, y.2)
    rw [G.pair'_some_of_src_none hs]
    intro h
    apply hne
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 h.2
  · change _ = G.toComplex.point (G.pair' (some y.1, y.2)) (flipParam (G.inv' (some y.1, y.2)) τ)
    rw [G.pair'_some_of_src_none hs, G.inv'_some_of_src_none hs]
    rfl

/-- **The adjunction space.** The quotient of `P.Space ⊕ Disk` by the gluing of the new disc is
homeomorphic to the space of the complex with the new disc. -/
def glueHomeomorph : Quot G.Rel ≃ₜ G.toComplex.Space :=
  homeomorphOfFibers (Quot.mk G.Rel ∘ G.split) G.toComplex.proj
    (isQuotientMap_quot_mk.comp G.isQuotientMap_split) G.toComplex.isQuotientMap_proj (by
      intro x x'
      simp only [comp_apply, quot_mk_eq_iff, PolyComplex.proj_eq_proj_iff]
      rw [eqvGen_comap_iff G.split G.surjective_split G.split_eq_iff]
      apply eqvGen_eq_of_le
      · rintro a b (hab | hab)
        · exact G.liftRel_le hab
        · obtain ⟨k, hk, f, hf, τ, hτ, ha, hb⟩ := hab
          obtain ⟨o, z⟩ := a
          cases o with
          | some j => cases ha
          | none =>
            have ha' : z = edgeDisk G.m k τ := Sum.inr_injective ha
            subst ha'
            obtain ⟨o', z'⟩ := b
            cases o' with
            | none => cases hb
            | some j' =>
              have hb' : P.proj ⟨j', z'⟩ = P.proj (P.point f (flipParam (G.flag k) τ)) :=
                Sum.inl_injective hb
              have h1 : Relation.EqvGen G.toComplex.Rel (G.lift ⟨j', z'⟩)
                  (G.lift (P.point f (flipParam (G.flag k) τ))) :=
                eqvGen_map G.lift (fun a b hab => G.liftRel_le ⟨a, b, rfl, rfl, hab⟩)
                  ((P.proj_eq_proj_iff).1 hb')
              refine .trans _ _ _ ?_ (.symm _ _ h1)
              refine .rel _ _ ⟨(none, k), hk, ?_, τ, hτ, rfl, ?_⟩
              · change G.pair' (none, k) ≠ (none, k)
                rw [G.pair'_none_of_att hf]
                simp
              · change _ = G.toComplex.point (G.pair' (none, k)) (flipParam (G.inv' (none, k)) τ)
                rw [G.pair'_none_of_att hf]
                rfl
      · rintro a b ⟨⟨o, k⟩, hy, hne, τ, hτ, rfl, rfl⟩
        cases o with
        | none =>
          change k < G.m at hy
          cases hatt : G.att k with
          | none =>
            exact absurd (G.pair'_none_of_att_none hatt) hne
          | some f =>
            refine .rel _ _ (Or.inr ⟨k, hy, f, hatt, τ, hτ, rfl, ?_⟩)
            change G.split (G.toComplex.point (G.pair' (none, k)) (G.flag k |> flipParam <| τ)) = _
            rw [G.pair'_none_of_att hatt]
            rfl
        | some j =>
          change k < P.e j at hy
          cases hs : G.src (j, k) with
          | some k' =>
            obtain ⟨hk', ha⟩ := G.src_eq_some_iff.1 hs
            refine .symm _ _ (.rel _ _ (Or.inr ⟨k', hk', (j, k), ha,
              flipParam (G.flag k') τ, flipParam_mem hτ, ?_, ?_⟩))
            · change G.split (G.toComplex.point (G.pair' (some j, k))
                (flipParam (G.inv' (some j, k)) τ)) = _
              rw [G.pair'_some_of_src hs, G.inv'_some_of_src hs]
              rfl
            · rw [flipParam_flipParam]
              rfl
          | none =>
            have hne' : P.pair (j, k) ≠ (j, k) := by
              intro h
              apply hne
              change G.pair' (some j, k) = (some j, k)
              rw [G.pair'_some_of_src_none hs, h]
            refine .rel _ _ (Or.inl ⟨P.point (j, k) τ, P.point (P.pair (j, k))
              (flipParam (P.inv (j, k)) τ), rfl, ?_, ⟨(j, k), hy, hne', τ, hτ, rfl, rfl⟩⟩)
            change G.toComplex.point (G.pair' (some j, k)) (flipParam (G.inv' (some j, k)) τ) = _
            rw [G.pair'_some_of_src_none hs, G.inv'_some_of_src_none hs]
            rfl)

/-- The adjunction homeomorphism on the points of `P`. -/
theorem glueHomeomorph_inl (a : P.Pt) :
    G.glueHomeomorph (Quot.mk G.Rel (.inl (P.proj a))) = G.toComplex.proj (G.lift a) :=
  homeomorphOfFibers_apply _ _ _ _ _ (G.lift a)

/-- The adjunction homeomorphism on the points of the new disc. -/
theorem glueHomeomorph_inr (z : Disk) :
    G.glueHomeomorph (Quot.mk G.Rel (.inr z)) = G.toComplex.proj ⟨none, z⟩ :=
  homeomorphOfFibers_apply _ _ _ _ _ (⟨none, z⟩ : G.toComplex.Pt)

/-- The free edges of the new complex: the edges of the new disc not glued to `P`, and the free
edges of `P` not glued to the new disc. -/
theorem toComplex_pair_eq_self_iff {y : Option P.ι × ℕ} (hy : G.toComplex.IsEdge y) :
    G.toComplex.pair y = y ↔
      (y.1 = none ∧ G.att y.2 = none) ∨
        ∃ j, y.1 = some j ∧ P.pair (j, y.2) = (j, y.2) ∧ G.src (j, y.2) = none := by
  obtain ⟨o, k⟩ := y
  cases o with
  | none =>
    change G.pair' (none, k) = (none, k) ↔ _
    cases h : G.att k with
    | none => simp [G.pair'_none_of_att_none h]
    | some f => simp [G.pair'_none_of_att h]
  | some j =>
    change G.pair' (some j, k) = (some j, k) ↔ _
    cases h : G.src (j, k) with
    | some k' => simp [G.pair'_some_of_src h, h]
    | none =>
      rw [G.pair'_some_of_src_none h]
      simp only [Prod.mk.injEq, Option.some.injEq, reduceCtorEq, false_and,
        exists_eq_left', h, and_true, false_or]
      constructor
      · intro h'; exact Prod.ext h'.1 h'.2
      · intro h'; rw [h']; exact ⟨rfl, rfl⟩

/-- The free boundary of the new complex, as the images of the free edges. -/
theorem freeBoundary_toComplex :
    G.toComplex.freeBoundary =
      {q | ∃ k < G.m, G.att k = none ∧ ∃ τ ∈ Icc (0 : ℝ) 1,
          q = G.toComplex.proj ⟨none, edgeDisk G.m k τ⟩} ∪
        {q | ∃ f : P.ι × ℕ, P.IsEdge f ∧ P.pair f = f ∧ G.src f = none ∧ ∃ τ ∈ Icc (0 : ℝ) 1,
          q = G.toComplex.proj (G.lift (P.point f τ))} := by
  ext q
  constructor
  · rintro ⟨y, hy, hfree, τ, hτ, rfl⟩
    rcases (G.toComplex_pair_eq_self_iff hy).1 hfree with ⟨h1, h2⟩ | ⟨j, h1, h2, h3⟩
    · obtain ⟨o, k⟩ := y
      simp only at h1 h2
      subst h1
      exact Or.inl ⟨k, hy, h2, τ, hτ, rfl⟩
    · obtain ⟨o, k⟩ := y
      simp only at h1 h2 h3
      subst h1
      exact Or.inr ⟨(j, k), hy, h2, h3, τ, hτ, rfl⟩
  · rintro (⟨k, hk, h, τ, hτ, rfl⟩ | ⟨f, hf, hfree, hs, τ, hτ, rfl⟩)
    · refine ⟨(none, k), hk, (G.toComplex_pair_eq_self_iff (y := (none, k)) hk).2
        (Or.inl ⟨rfl, h⟩), τ, hτ, rfl⟩
    · refine ⟨(some f.1, f.2), hf, (G.toComplex_pair_eq_self_iff (y := (some f.1, f.2)) hf).2
        (Or.inr ⟨f.1, rfl, hfree, hs⟩), τ, hτ, rfl⟩

end GlueData

end PolyComplex

end TopComb.Surface
