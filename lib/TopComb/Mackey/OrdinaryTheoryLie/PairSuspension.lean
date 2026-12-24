module

public import TopComb.EquivariantHomotopy.FamilyHomology.Triple
public import TopComb.GCW.Cylinder
public import TopComb.Mackey.OrdinaryTheoryLie.PullbackTheories

/-!
# The suspension of a pair of `G`-spaces

For a pair `P = (X, A)` of `G`-spaces let `ΣP = (I, ∂I) × (X, A) = (I × X, ∂I × X ∪ I × A)`. Every
equivariant homology theory `h` for the topological group `G` has a natural suspension isomorphism
`h_{q+1}(ΣP) ≅ h_q(P)`, for every pair `P`.

* `GTopPair.suspend P`, `GTopPair.suspendMap f`: the suspension of pairs and of maps of pairs;
* `GHomologyTheory.suspension`: the isomorphism. It is the connecting homomorphism of the triple
  `(I × X, ∂I × X ∪ I × A, 1 × X ∪ I × A)` followed by the inverse of the excision isomorphism
  `h_q(X, A) ≅ h_q(∂I × X ∪ I × A, 1 × X ∪ I × A)`, `x ↦ (0, x)`;
* `GHomologyTheory.suspension_map`: naturality for maps of pairs;
* `GHomologyTheory.Transformation.app_suspension`: natural transformations of homology theories
  commute with the suspension.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function unitInterval

namespace TopComb

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace GTopPair

variable (P : GTopPair G)

/-- **The suspension** `(I, ∂I) × (X, A) = (I × X, ∂I × X ∪ I × A)` of a pair `(X, A)`. -/
abbrev suspend : GTopPair G where
  carrier := GCyl P.carrier
  sub :=
    { carrier := {p | (p.1 = 0 ∨ p.1 = 1) ∨ p.2 ∈ P.sub}
      smul_mem' := fun g _ hp => hp.imp id fun h => P.sub.smul_mem g h }

/-- The suspension of a map of pairs. -/
abbrev suspendMap {P Q : GTopPair G} (f : P ⟶ Q) : suspend P ⟶ suspend Q where
  toMap :=
    { toFun := fun p => (p.1, f.toMap p.2)
      continuous_toFun := Continuous.prodMk continuous_fst
        (f.toMap.continuous.comp continuous_snd)
      map_smul' := fun g p => Prod.ext rfl (f.toMap.map_smul g p.2) }
  mapsTo _ hp := hp.imp id fun h => f.mapsTo _ h

/-- The subspace `1 × X ∪ I × A` of `I × X`. -/
def upperSub : SubMulAction G (GCyl P.carrier) where
  carrier := {p | p.1 = 1 ∨ p.2 ∈ P.sub}
  smul_mem' g _ hp := hp.imp id fun h => P.sub.smul_mem g h

theorem upperSub_le : P.upperSub ≤ (suspend P).sub :=
  fun _ hp => hp.imp Or.inr id

/-- The map `(X, A) → (∂I × X ∪ I × A, 1 × X ∪ I × A)`, `x ↦ (0, x)`. -/
abbrev lowerEnd : P ⟶ within (suspend P).sub P.upperSub where
  toMap :=
    { toFun := fun x => ⟨(0, x), Or.inl (Or.inl rfl)⟩
      continuous_toFun := (Continuous.prodMk continuous_const continuous_id).subtype_mk _
      map_smul' := fun _ _ => rfl }
  mapsTo _ hx := Or.inr hx

end GTopPair

open GTopPair

namespace GHomologyTheory

variable (h : GHomologyTheory.{v} G) (P : GTopPair G)

/-- `h_*(I × X, 1 × X ∪ I × A) = 0`. -/
theorem subsingleton_upperSub (q : ℤ) :
    Subsingleton ((h.h q).obj (⟨GCyl P.carrier, P.upperSub⟩ : GTopPair G)) := by
  let Q : GTopPair G := ⟨GCyl P.carrier, P.upperSub⟩
  have h0 := h.subsingleton_of_sub_eq_top (within P.upperSub P.upperSub) (fun x => x.2) q
  let r : Q ⟶ within P.upperSub P.upperSub :=
    ⟨⟨⟨fun p => ⟨(1, p.2), Or.inl rfl⟩,
      (Continuous.prodMk continuous_const continuous_snd).subtype_mk _⟩, fun _ _ => rfl⟩,
      fun _ _ => Or.inl rfl⟩
  have H : GHomotopic (r ≫ withinToPair P.upperSub P.upperSub) (𝟙 Q) := by
    refine GHomotopic.symm ⟨⟨fun p => ((⟨max (p.1 : ℝ) p.2.1, le_max_of_le_left p.1.2.1,
      max_le p.1.2.2 p.2.1.2.2⟩ : I), p.2.2), ?_⟩, fun x => ?_, fun x => ?_, fun _ _ _ => rfl,
      fun t x hx => hx.imp (fun h1 => ?_) id⟩
    · exact Continuous.prodMk (Continuous.subtype_mk ((continuous_subtype_val.comp
        continuous_fst).max (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))) _)
        (continuous_snd.comp continuous_snd)
    · exact Prod.ext (Subtype.ext (max_eq_right x.1.2.1)) rfl
    · exact Prod.ext (Subtype.ext (max_eq_left x.1.2.2)) rfl
    · refine Subtype.ext ?_
      change max (t : ℝ) (x.1 : I) = 1
      rw [h1]
      exact max_eq_right t.2.2
  refine ⟨fun x y => ?_⟩
  rw [← h.map_map_of_gHomotopic q H x, ← h.map_map_of_gHomotopic q H y,
    Subsingleton.elim (h.map q r x) (h.map q r y)]

/-- The excision isomorphism `h_q(X, A) ≅ h_q(∂I × X ∪ I × A, 1 × X ∪ I × A)`. -/
theorem bijective_map_lowerEnd (q : ℤ) : Bijective (h.map q (lowerEnd P)) := by
  let B : SubMulAction G (GCyl P.carrier) := (suspend P).sub
  let S : SubMulAction G B := ⟨{p | (p.1.1 : ℝ) < 1 / 2}, fun _ _ hp => hp⟩
  have hc : Continuous fun p : B => (p.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have h1 : closure (S : Set B)ᶜ ⊆ interior (within B P.upperSub).sub := by
    have h2 : (S : Set B)ᶜ = {p | 1 / 2 ≤ (p.1.1 : ℝ)} := Set.ext fun p =>
      not_lt (a := (p.1.1 : ℝ)) (b := 1 / 2)
    rw [h2, (isClosed_le continuous_const hc).closure_eq]
    have h3 : {p : B | 0 < (p.1.1 : ℝ)} ⊆ (within B P.upperSub).sub := by
      rintro ⟨p, (hp | hp) | hp⟩ h0
      · have h0 : 0 < (p.1 : ℝ) := h0
        rw [show p.1 = 0 from hp] at h0
        exact absurd h0 (lt_irrefl _)
      · exact Or.inl hp
      · exact Or.inr hp
    refine subset_trans (fun p hp => ?_)
      (interior_maximal h3 (isOpen_lt continuous_const hc))
    exact lt_of_lt_of_le (by norm_num) (show 1 / 2 ≤ (p.1.1 : ℝ) from hp)
  have hS : ∀ p : S, p.1 ∈ (within B P.upperSub).sub → p.1.1.2 ∈ P.sub := fun p hp =>
    hp.resolve_left fun h2 => by
      have h3 : (p.1.1.1 : ℝ) < 1 / 2 := p.2
      rw [show p.1.1.1 = 1 from h2] at h3
      norm_num at h3
  have h0S : ∀ x, (lowerEnd P).toMap x ∈ S := fun x => by
    change ((0 : I) : ℝ) < 1 / 2
    norm_num
  let i : P ⟶ within S (within B P.upperSub).sub :=
    ⟨⟨⟨fun x => ⟨(lowerEnd P).toMap x, h0S x⟩, (lowerEnd P).toMap.continuous.subtype_mk _⟩,
      fun _ _ => rfl⟩, fun x hx => (lowerEnd P).mapsTo x hx⟩
  let r : within S (within B P.upperSub).sub ⟶ P :=
    ⟨⟨⟨fun p => p.1.1.2, continuous_snd.comp ((inclMap B).continuous.comp
      (inclMap S).continuous)⟩, fun _ _ => rfl⟩, fun p hp => hS p hp⟩
  have hi : Bijective (h.map q i) := by
    refine h.bijective_map_of_gHomotopic q i r (.refl _) ?_
    refine ⟨⟨fun p => ⟨⟨(p.1 * p.2.1.1.1, p.2.1.1.2), ?_⟩, ?_⟩, ?_⟩, fun x => ?_, fun x => ?_,
      fun _ _ _ => rfl, fun t x hx => Or.inr (hS x hx)⟩
    · rcases p.2.1.2 with (h2 | h2) | h2
      · exact Or.inl (Or.inl (by rw [h2, mul_zero]))
      · have h3 : (p.2.1.1.1 : ℝ) < 1 / 2 := p.2.2
        rw [h2] at h3
        norm_num at h3
      · exact Or.inr h2
    · have h3 : (p.2.1.1.1 : ℝ) < 1 / 2 := p.2.2
      change (p.1 : ℝ) * p.2.1.1.1 < 1 / 2
      nlinarith [p.1.2.1, p.1.2.2, p.2.1.1.1.2.1]
    · have hf : Continuous fun p : I × S => p.2.1.1.1 := continuous_fst.comp
        ((inclMap B).continuous.comp ((inclMap S).continuous.comp continuous_snd))
      have hs : Continuous fun p : I × S => p.2.1.1.2 := continuous_snd.comp
        ((inclMap B).continuous.comp ((inclMap S).continuous.comp continuous_snd))
      exact ((Continuous.prodMk (continuous_fst.mul hf) hs).subtype_mk _).subtype_mk _
    · exact Subtype.ext (Subtype.ext (Prod.ext (zero_mul _) rfl))
    · exact Subtype.ext (Subtype.ext (Prod.ext (one_mul _) rfl))
  have h4 := (h.excision q (within B P.upperSub) S h1).comp hi
  have h5 : h.map q (withinToPair S (within B P.upperSub).sub) ∘ h.map q i =
      h.map q (lowerEnd P) := funext fun x => h.map_map q _ _ x
  exact h5 ▸ h4

theorem bijective_tripleδ_suspend (q : ℤ) :
    Bijective (h.tripleδ P.upperSub (suspend P).sub q) := by
  have h1 := h.subsingleton_upperSub P
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (h.exact_proj_tripleδ P.upperSub_le q x).1 hx
    have := h1 (q + 1)
    rw [Subsingleton.elim y 0, map_zero]
  · intro y
    have := h1 q
    exact (h.exact_tripleδ_incl P.upperSub_le q y).1 (Subsingleton.elim _ _)

/-- **The suspension isomorphism** `h_{q+1}((I, ∂I) × (X, A)) ≅ h_q(X, A)`. -/
def suspension (q : ℤ) : (h.h (q + 1)).obj (suspend P) ≃+ (h.h q).obj P :=
  (AddEquiv.ofBijective _ (h.bijective_tripleδ_suspend P q)).trans
    (AddEquiv.ofBijective _ (h.bijective_map_lowerEnd P q)).symm

theorem map_lowerEnd_suspension (q : ℤ) (x : (h.h (q + 1)).obj (suspend P)) :
    h.map q (lowerEnd P) (h.suspension P q x) = h.tripleδ P.upperSub (suspend P).sub q x :=
  (AddEquiv.ofBijective _ (h.bijective_map_lowerEnd P q)).apply_symm_apply _

variable {P}

/-- **The suspension isomorphism is natural.** -/
theorem suspension_map {Q : GTopPair G} (f : P ⟶ Q) (q : ℤ)
    (x : (h.h (q + 1)).obj (suspend P)) :
    h.suspension Q q (h.map (q + 1) (suspendMap f) x) = h.map q f (h.suspension P q x) := by
  apply (h.bijective_map_lowerEnd Q q).1
  rw [map_lowerEnd_suspension]
  refine (h.tripleδ_naturality (A := P.upperSub) (A' := Q.upperSub) (suspendMap f).toMap
    (fun p hp => Or.imp id (fun h => f.mapsTo _ h) hp) (suspendMap f).mapsTo q x).trans ?_
  rw [← map_lowerEnd_suspension, h.map_map, h.map_map]
  rfl

end GHomologyTheory

namespace GHomologyTheory.Transformation

variable {h : GHomologyTheory.{w} G} {k : GHomologyTheory.{v} G} (t : h.Transformation k)

/-- A transformation of homology theories commutes with the connecting homomorphisms of triples. -/
theorem app_tripleδ {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (A B : SubMulAction G Z) (q : ℤ) (x : (h.h (q + 1)).obj (⟨Z, B⟩ : GTopPair G)) :
    t.app q (within B A) (h.tripleδ A B q x) =
      k.tripleδ A B q (t.app (q + 1) (⟨Z, B⟩ : GTopPair G) x) :=
  (t.naturality q (toPair (within B A)) _).trans
    (congrArg (k.map q (toPair (within B A))) (t.app_d q ⟨Z, B⟩ x))

/-- **Transformations of homology theories commute with the suspension of pairs.** -/
theorem app_suspension (P : GTopPair G) (q : ℤ) (x : (h.h (q + 1)).obj (suspend P)) :
    t.app q P (h.suspension P q x) = k.suspension P q (t.app (q + 1) (suspend P) x) := by
  apply (k.bijective_map_lowerEnd P q).1
  rw [k.map_lowerEnd_suspension, ← t.naturality, h.map_lowerEnd_suspension]
  exact t.app_tripleδ _ _ q x

end GHomologyTheory.Transformation

end TopComb
