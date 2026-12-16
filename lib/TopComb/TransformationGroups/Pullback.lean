module

public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.OrbitSpace

/-!
# Pull-backs of `G`-spaces

The pull-back `h*X` of a `G`-space `X` along a map `h : B → X/G` (G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), Chapter I, Section 6(B)): the subspace of
`B × X` of pairs `(b, x)` with `h(b) = π(x)`, with `G` acting on the second coordinate.

* `Pullback h`, with its topology, its action, `ContinuousSMul` and `T2Space`; the projections
  `Pullback.fst : h*X → B` (open and onto) and `Pullback.snd : h*X → X` (equivariant).
* `Pullback.orbitHomeomorph h : (h*X)/G ≃ₜ B`, the canonical homeomorphism; `h*X` is compact
  for compact `G` and `B` (`Pullback.compactSpace`).
* `Pullback.lift`, `Pullback.existsUnique_lift`: the universal property of pull-backs.
* `Pullback.orbitStructure_eq`: the orbit structure of `h*X` is `τ ∘ h` (Exercise I.5).
* `Pullback.exists_equivariantHomeomorph_lift`: for compact `G`, a `G`-space `W` with maps
  `α : W → B` inducing a homeomorphism `W/G ≃ₜ B` and `β : W → X` equivariant with
  `G_{β(w)} ⊆ G_w`, over `h`, is equivalent to `h*X` through the canonical map.
-/

@[expose] public section

open Set Filter Topology MulAction

namespace TopComb

variable {G X B : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace B]

/-- **The pull-back `h*X`.** For a map `h : B → X/G`, the subspace of `B × X` of the pairs
`(b, x)` with `h(b) = π(x)`, on which `G` acts through the second coordinate (Bredon,
*Introduction to Compact Transformation Groups*, Chapter I, Section 6(B) (p. 47)). -/
def Pullback (h : C(B, orbitRel.Quotient G X)) : Type _ :=
  {p : B × X // h p.1 = Quotient.mk (orbitRel G X) p.2}

namespace Pullback

variable {h : C(B, orbitRel.Quotient G X)}

instance instTopologicalSpace : TopologicalSpace (Pullback h) := instTopologicalSpaceSubtype

instance instT2Space [T2Space B] [T2Space X] : T2Space (Pullback h) :=
  inferInstanceAs (T2Space {p : B × X // h p.1 = Quotient.mk (orbitRel G X) p.2})

/-- The point `(b, x)` of `h*X`, for `h(b) = π(x)`. -/
def mk (b : B) (x : X) (hbx : h b = Quotient.mk (orbitRel G X) x) : Pullback h := ⟨(b, x), hbx⟩

variable (h) in
/-- The projection `h*X → B` (the book's `π'`). -/
def fst : C(Pullback h, B) := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

variable (h) in
/-- The projection `h*X → X` (the book's `h'`). -/
def snd : C(Pullback h, X) := ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩

theorem apply_fst (p : Pullback h) : h (fst h p) = Quotient.mk (orbitRel G X) (snd h p) := p.2

@[simp]
theorem fst_mk (b : B) (x : X) (hbx : h b = Quotient.mk (orbitRel G X) x) :
    fst h (mk b x hbx) = b :=
  rfl

@[simp]
theorem snd_mk (b : B) (x : X) (hbx : h b = Quotient.mk (orbitRel G X) x) :
    snd h (mk b x hbx) = x :=
  rfl

@[ext]
theorem ext {p q : Pullback h} (h₁ : fst h p = fst h q) (h₂ : snd h p = snd h q) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

instance instMulAction : MulAction G (Pullback h) where
  smul g p := mk (fst h p) (g • snd h p) ((apply_fst p).trans (quotient_mk_orbitRel_smul g _).symm)
  one_smul p := ext rfl (one_smul G (snd h p))
  mul_smul g g' p := ext rfl (mul_smul g g' (snd h p))

@[simp]
theorem fst_smul (g : G) (p : Pullback h) : fst h (g • p) = fst h p :=
  rfl

@[simp]
theorem snd_smul (g : G) (p : Pullback h) : snd h (g • p) = g • snd h p :=
  rfl

instance instContinuousSMul [TopologicalSpace G] [ContinuousSMul G X] :
    ContinuousSMul G (Pullback h) :=
  ⟨Continuous.subtype_mk (f := fun p : G × Pullback h => (fst h p.2, p.1 • snd h p.2))
    (((fst h).continuous.comp continuous_snd).prodMk
      (continuous_fst.smul ((snd h).continuous.comp continuous_snd))) _⟩

variable (h) in
/-- The projection `h*X → X` as an equivariant map. -/
def sndEquivariantMap : EquivariantMap G (Pullback h) X :=
  ⟨snd h, fun _ _ => rfl⟩

@[simp]
theorem coe_sndEquivariantMap : ⇑(sndEquivariantMap h) = ⇑(snd h) :=
  rfl

/-- The isotropy group of `(b, x) ∈ h*X` is `G_x`. -/
theorem stabilizer_eq (p : Pullback h) : stabilizer G p = stabilizer G (snd h p) := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  exact ⟨fun hg => congrArg (snd h) hg, fun hg => ext rfl hg⟩

/-- Two points of `h*X` lie in the same orbit exactly when they have the same image in `B`. -/
theorem orbitRel_iff {p q : Pullback h} : orbitRel G (Pullback h) p q ↔ fst h p = fst h q := by
  rw [orbitRel_apply, mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ => hg ▸ rfl, fun hpq => ?_⟩
  have : Quotient.mk (orbitRel G X) (snd h p) = Quotient.mk (orbitRel G X) (snd h q) := by
    rw [← apply_fst, ← apply_fst, hpq]
  obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact this))
  exact ⟨g, ext hpq.symm hg⟩

theorem fst_surjective : Function.Surjective (fst h) := fun b =>
  ⟨mk b (h b).out (Quotient.out_eq (h b)).symm, rfl⟩

/-- The projection `h*X → B` is open (Bredon, *Introduction to Compact Transformation Groups*,
Chapter I, Section 6(B)): the image of `(U × V) ∩ h*X` is `U ∩ h⁻¹(π(V))`. -/
theorem isOpenMap_fst [TopologicalSpace G] [ContinuousConstSMul G X] : IsOpenMap (fst h) := by
  refine IsOpenMap.of_nhds_le fun p V hV => ?_
  have hV' : fst h ⁻¹' V ∈ 𝓝 p := hV
  obtain ⟨u, hu, hus⟩ := (mem_nhds_induced (Subtype.val : Pullback h → B × X) p _).1 hV'
  obtain ⟨A, hA, C, hC, hAC⟩ := mem_nhds_prod_iff.1 hu
  obtain ⟨A', hA'A, hA'o, hpA'⟩ := mem_nhds_iff.1 hA
  obtain ⟨C', hC'C, hC'o, hpC'⟩ := mem_nhds_iff.1 hC
  have hopen : IsOpen (A' ∩ h ⁻¹' (Quotient.mk (orbitRel G X) '' C')) :=
    hA'o.inter ((isOpenQuotientMap_quotientMk.isOpenMap _ hC'o).preimage h.continuous)
  have hmem : fst h p ∈ A' ∩ h ⁻¹' (Quotient.mk (orbitRel G X) '' C') :=
    ⟨hpA', by rw [mem_preimage, apply_fst]; exact mem_image_of_mem _ hpC'⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
  rintro b ⟨hb, x, hx, hxb⟩
  exact hus (show (mk b x hxb.symm).1 ∈ u from hAC ⟨hA'A hb, hC'C hx⟩)

/-- The map `(h*X)/G → B` induced by `fst`. -/
def orbitLift (h : C(B, orbitRel.Quotient G X)) : orbitRel.Quotient G (Pullback h) → B :=
  Quotient.lift (fst h) fun _ _ hpq => orbitRel_iff.1 hpq

theorem orbitLift_bijective : Function.Bijective (orbitLift h) := by
  refine ⟨fun q q' hqq' => ?_, fun b => ?_⟩
  · induction q using Quotient.inductionOn with
    | h p =>
      induction q' using Quotient.inductionOn with
      | h p' => exact Quotient.sound (orbitRel_iff.2 hqq')
  · obtain ⟨p, rfl⟩ := fst_surjective (h := h) b
    exact ⟨Quotient.mk _ p, rfl⟩

/-- **The orbit space of a pull-back.** The projection `h*X → B` induces a homeomorphism
`u : (h*X)/G ≃ₜ B` (Bredon, *Introduction to Compact Transformation Groups*, Chapter I,
Section 6(B) (p. 48)). -/
noncomputable def orbitHomeomorph [TopologicalSpace G] [ContinuousConstSMul G X]
    (h : C(B, orbitRel.Quotient G X)) : orbitRel.Quotient G (Pullback h) ≃ₜ B :=
  (Equiv.ofBijective (orbitLift h) orbitLift_bijective).toHomeomorphOfContinuousOpen
    ((fst h).continuous.quotient_lift _) fun U hU => by
      have : orbitLift h '' U = fst h '' (Quotient.mk (orbitRel G (Pullback h)) ⁻¹' U) := by
        conv_lhs => rw [← image_preimage_eq U Quotient.mk_surjective]
        rw [image_image]
        rfl
      change IsOpen (orbitLift h '' U)
      rw [this]
      exact isOpenMap_fst _ (hU.preimage continuous_quotient_mk')

section Topological

variable [TopologicalSpace G] [ContinuousConstSMul G X]

@[simp]
theorem orbitHomeomorph_mk (p : Pullback h) :
    orbitHomeomorph h (Quotient.mk (orbitRel G (Pullback h)) p) = fst h p :=
  rfl

/-- **Exercise I.5, first part.** The orbit structure of the `G`-space `h*X` is (through the
canonical homeomorphism `(h*X)/G ≃ₜ B`) the orbit structure `τ ∘ h` of `B` (Bredon,
*Introduction to Compact Transformation Groups*, Chapter I, Exercise 5 (p. 68)). -/
theorem orbitStructure_eq (q : orbitRel.Quotient G (Pullback h)) :
    orbitStructure G q = orbitStructure G (h (orbitHomeomorph h q)) := by
  induction q using Quotient.inductionOn with
  | h p =>
    rw [orbitHomeomorph_mk, apply_fst, orbitStructure_mk, orbitStructure_mk, orbitTypeOf,
      orbitTypeOf, stabilizer_eq]

/-- The map of orbit spaces induced by `snd : h*X → X` is `h` composed with the canonical
homeomorphism `(h*X)/G ≃ₜ B`. -/
theorem orbitSpaceMap_snd (q : orbitRel.Quotient G (Pullback h)) :
    orbitSpaceMap (snd h) (fun _ _ => rfl) q = h (orbitHomeomorph h q) := by
  induction q using Quotient.inductionOn with
  | h p => exact (apply_fst p).symm

/-- For compact `G` and compact `B`, the pull-back `h*X` is compact, since its orbit space is
homeomorphic to `B` (Theorem I.3.1 of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem compactSpace [IsTopologicalGroup G] [ContinuousSMul G X] [CompactSpace G]
    [CompactSpace B] : CompactSpace (Pullback h) :=
  compactSpace_iff_orbitRel_quotient.2 (orbitHomeomorph h).symm.compactSpace

end Topological

/-! ### The universal property -/

section Lift

variable {W : Type*} [TopologicalSpace W] [MulAction G W]

/-- **The universal property of pull-backs.** For a map `α : W → B` constant on orbits and an
equivariant `β : W → X` with `h ∘ α = π ∘ β`, the equivariant map `w ↦ (α(w), β(w))` into
`h*X`. -/
def lift (α : C(W, B)) (β : EquivariantMap G W X)
    (hαβ : ∀ w, h (α w) = Quotient.mk (orbitRel G X) (β w)) (hα : ∀ (g : G) w, α (g • w) = α w) :
    EquivariantMap G W (Pullback h) :=
  ⟨⟨fun w => mk (α w) (β w) (hαβ w), (α.continuous.prodMk β.continuous).subtype_mk _⟩,
    fun g w => ext (hα g w) (β.map_smul g w)⟩

variable {α : C(W, B)} {β : EquivariantMap G W X}
  {hαβ : ∀ w, h (α w) = Quotient.mk (orbitRel G X) (β w)} {hα : ∀ (g : G) w, α (g • w) = α w}

@[simp]
theorem fst_lift (w : W) : fst h (lift α β hαβ hα w) = α w :=
  rfl

@[simp]
theorem snd_lift (w : W) : snd h (lift α β hαβ hα w) = β w :=
  rfl

/-- **The universal property of pull-backs** (Bredon, *Introduction to Compact Transformation
Groups*, Chapter I, Section 6(B) (p. 47)): `lift` is the unique equivariant map `θ : W → h*X`
with `fst ∘ θ = α` and `snd ∘ θ = β`. -/
theorem existsUnique_lift (α : C(W, B)) (β : EquivariantMap G W X)
    (hαβ : ∀ w, h (α w) = Quotient.mk (orbitRel G X) (β w)) (hα : ∀ (g : G) w, α (g • w) = α w) :
    ∃! θ : EquivariantMap G W (Pullback h), ∀ w, fst h (θ w) = α w ∧ snd h (θ w) = β w :=
  ⟨lift α β hαβ hα, fun _ => ⟨rfl, rfl⟩, fun _ hθ =>
    DFunLike.ext _ _ fun w => ext (hθ w).1 (hθ w).2⟩

/-- **Equivalence with a pull-back.** For compact `G`, let `W` be a `G`-space with a
homeomorphism `e : W/G ≃ₜ B`, `α = e ∘ π`, and an equivariant `β : W → X` with `h ∘ α = π ∘ β`
and `G_{β(w)} ⊆ G_w` (for instance, `β` preserves the orbit structure). Then the canonical map
`W → h*X` is an equivalence of `G`-spaces. -/
theorem exists_equivariantHomeomorph_lift [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G W] [ContinuousSMul G X] [CompactSpace G] [T2Space B] [T2Space X]
    (e : orbitRel.Quotient G W ≃ₜ B) (β : EquivariantMap G W X)
    (hαβ : ∀ w, h (e (Quotient.mk (orbitRel G W) w)) = Quotient.mk (orbitRel G X) (β w))
    (hstab : ∀ w, stabilizer G (β w) ≤ stabilizer G w) :
    ∃ θ : EquivariantHomeomorph G W (Pullback h),
      ∀ w, fst h (θ w) = e (Quotient.mk (orbitRel G W) w) ∧ snd h (θ w) = β w := by
  let α : C(W, B) := ⟨fun w => e (Quotient.mk (orbitRel G W) w),
    e.continuous.comp continuous_quotient_mk'⟩
  have hα : ∀ (g : G) w, α (g • w) = α w := fun g w => by
    simp only [α, ContinuousMap.coe_mk, quotient_mk_orbitRel_smul]
  let θ := lift α β hαβ hα
  have hq : orbitSpaceMap θ θ.map_smul = (orbitHomeomorph h).symm ∘ e := by
    funext q
    induction q using Quotient.inductionOn with
    | h w => exact (orbitHomeomorph h).injective (by simp [θ, α])
  obtain ⟨φ, hφ⟩ := exists_equivariantHomeomorph_of_stabilizer_le θ
    (fun w => by rw [stabilizer_eq]; exact hstab w)
    (hq ▸ (orbitHomeomorph h).symm.bijective.comp e.bijective)
    (hq ▸ (orbitHomeomorph h).symm.isOpenMap.comp e.isOpenMap)
  exact ⟨φ, fun w => by rw [hφ]; exact ⟨rfl, rfl⟩⟩

end Lift

end Pullback

end TopComb
