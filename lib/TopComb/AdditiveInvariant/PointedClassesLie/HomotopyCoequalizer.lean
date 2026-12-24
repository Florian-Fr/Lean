module

public import TopComb.AdditiveInvariant.PointedClasses.AdjunctionComplex
public import TopComb.EquivariantHomotopy.HomotopyRep.GHomotopyEquivalence
public import TopComb.GCW.Cylinder

/-!
# Homotopy coequalizers of `G`-maps

Let `f₀, f₁ : Q → E` be `G`-maps. The homotopy coequalizer `HoCoeq f₀ f₁` arises from the disjoint
union of `E` and the cylinder `[0, 1] × Q` by identifying `(0, q)` with `f₀ q` and `(1, q)` with
`f₁ q`. Mapping telescopes and double mapping cylinders are homotopy coequalizers.

* `HoCoeq.desc`, `HoCoeq.isGHomotopic`: maps and homotopies out of `HoCoeq f₀ f₁`;
* `HoCoeq.dominated_base`, `HoCoeq.dominated_source`: if `E` is dominated by `E'`, or `Q` by `Q'`,
  then `HoCoeq f₀ f₁` is dominated by the homotopy coequalizer of the corresponding maps;
* `HoCoeq.gHomotopyEquivalent_of_homotopic`: homotopic maps have homotopy equivalent homotopy
  coequalizers.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace TopComb

universe u v

/-! ### Domination -/

/-- The `G`-space `X` is **dominated** by the `G`-space `Y`: there are `G`-maps `i : X → Y` and
`r : Y → X` such that `r i` is `G`-homotopic to the identity of `X`. -/
def GDominated (G X Y : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ∃ (i : GMap G X Y) (r : GMap G Y X), IsGHomotopic G (r.1.comp i.1) (ContinuousMap.id X)

section Dominated

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] [TopologicalSpace Z] [MulAction G Z]

/-- A `G`-space is dominated by every `G`-space of the same `G`-homotopy type. -/
theorem GHomotopyEquivalent.gDominated (h : GHomotopyEquivalent G X Y) : GDominated G X Y := by
  obtain ⟨f, g, h, -⟩ := h
  exact ⟨f, g, h⟩

/-- Domination is transitive. -/
theorem GDominated.trans (h : GDominated G X Y) (h' : GDominated G Y Z) : GDominated G X Z := by
  obtain ⟨i, r, h⟩ := h
  obtain ⟨i', r', h'⟩ := h'
  exact ⟨i'.comp i, r.comp r', ((h'.comp_left r).comp_right i).trans h⟩

end Dominated

/-! ### Paths in three parts -/

section ThreePart

variable {Q Z : Type*} [TopologicalSpace Q] [TopologicalSpace Z]

/-- The projection of the real line to the unit interval. -/
abbrev toI (s : ℝ) : I := projIcc 0 1 zero_le_one s

/-- The retraction of the real line onto the unit interval is continuous. -/
@[fun_prop]
theorem continuous_toI : Continuous toI := continuous_projIcc

/-- The retraction is the identity on the unit interval. -/
theorem toI_coe (t : I) : toI t = t := projIcc_val _ t

/-- The retraction maps the numbers `s ≤ 0` to `0`. -/
theorem toI_of_le_zero {s : ℝ} (h : s ≤ 0) : toI s = 0 := projIcc_of_le_left _ h

/-- The retraction maps the numbers `s ≥ 1` to `1`. -/
theorem toI_of_one_le {s : ℝ} (h : 1 ≤ s) : toI s = 1 := projIcc_of_right_le _ h

/-- The path which is `α(1 + s)` for `s ≤ 0`, `γ(s)` for `0 ≤ s ≤ 1` and `β(2 - s)` for `s ≥ 1`. -/
def threePart (α γ β : I × Q → Z) (p : ℝ × Q) : Z :=
  if p.1 ≤ 0 then α (toI (1 + p.1), p.2) else
    if p.1 ≤ 1 then γ (toI p.1, p.2) else β (toI (2 - p.1), p.2)

/-- The map composed of three homotopies is continuous if their ends fit together. -/
theorem continuous_threePart {α γ β : I × Q → Z} (hα : Continuous α) (hγ : Continuous γ)
    (hβ : Continuous β) (h₀ : ∀ q, α (1, q) = γ (0, q)) (h₁ : ∀ q, β (1, q) = γ (1, q)) :
    Continuous (threePart α γ β) := by
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
    (by fun_prop) continuous_const ?_) (by fun_prop) continuous_const ?_
  · rintro ⟨s, q⟩ (rfl : s = 1)
    change γ (toI 1, q) = β (toI (2 - 1), q)
    rw [toI_of_one_le le_rfl, toI_of_one_le (by norm_num), h₁]
  · rintro ⟨s, q⟩ (rfl : s = 0)
    change α (toI (1 + 0), q) = if (0 : ℝ) ≤ 1 then γ (toI 0, q) else _
    rw [ite_eq_left (zero_le_one : (0 : ℝ) ≤ 1), toI_of_le_zero le_rfl,
      toI_of_one_le (by norm_num), h₀]

omit [TopologicalSpace Q] [TopologicalSpace Z] in
/-- For `s ≤ 0` the composed map is given by the first homotopy. -/
theorem threePart_of_le_zero {α γ β : I × Q → Z} {s : ℝ} (hs : s ≤ 0) (q : Q) :
    threePart α γ β (s, q) = α (toI (1 + s), q) := ite_eq_left hs

omit [TopologicalSpace Q] [TopologicalSpace Z] in
/-- For `0 ≤ s ≤ 1` the composed map is given by the second homotopy. -/
theorem threePart_of_mem {α γ β : I × Q → Z} (h₀ : ∀ q, α (1, q) = γ (0, q)) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (q : Q) : threePart α γ β (s, q) = γ (toI s, q) := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [threePart_of_le_zero le_rfl, toI_of_le_zero le_rfl, toI_of_one_le (by norm_num), h₀]
  · exact (ite_eq_right hs.not_ge).trans (ite_eq_left hs')

omit [TopologicalSpace Q] [TopologicalSpace Z] in
/-- For `s ≥ 1` the composed map is given by the third homotopy. -/
theorem threePart_of_one_le {α γ β : I × Q → Z} (h₁ : ∀ q, β (1, q) = γ (1, q)) {s : ℝ}
    (hs : 1 ≤ s) (q : Q) : threePart α γ β (s, q) = β (toI (2 - s), q) := by
  refine (ite_eq_right (by linarith : ¬ s ≤ 0)).trans ?_
  rcases hs.eq_or_lt with rfl | hs
  · refine (ite_eq_left le_rfl).trans ?_
    change γ (toI 1, q) = _
    rw [toI_of_one_le le_rfl, toI_of_one_le (by norm_num), h₁]
  · exact ite_eq_right hs.not_ge

omit [TopologicalSpace Q] [TopologicalSpace Z] in
/-- The map composed of three equivariant homotopies is equivariant. -/
theorem threePart_smul {G : Type*} [Group G] [MulAction G Q] [MulAction G Z] {α γ β : I × Q → Z}
    (hα : ∀ (g : G) t q, α (t, g • q) = g • α (t, q))
    (hγ : ∀ (g : G) t q, γ (t, g • q) = g • γ (t, q))
    (hβ : ∀ (g : G) t q, β (t, g • q) = g • β (t, q)) (g : G) (s : ℝ) (q : Q) :
    threePart α γ β (s, g • q) = g • threePart α γ β (s, q) := by
  simp only [threePart]
  split_ifs
  exacts [hα g _ q, hγ g _ q, hβ g _ q]

end ThreePart

/-! ### The homotopy coequalizer -/

variable {G : Type v} [Group G] {Q E Q' E' Z : Type u} [TopologicalSpace Q] [TopologicalSpace E]
  [MulAction G Q] [MulAction G E] [TopologicalSpace Q'] [TopologicalSpace E']
  [MulAction G Q'] [MulAction G E'] [TopologicalSpace Z] [MulAction G Z]

/-- The two ends of the cylinder `[0, 1] × Q`. -/
def cylEnds (Q : Type u) : Set (GCyl Q) := {p | p.1 = 0 ∨ p.1 = 1}

/-- The two ends of the cylinder form a closed subset. -/
theorem isClosed_cylEnds : IsClosed (cylEnds Q) :=
  (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_fst)

namespace HoCoeq

variable (f₀ f₁ : GMap G Q E)

/-- The attaching map of the cylinder: `f₀` at the end `0` and `f₁` at the end `1`. -/
def glue (p : cylEnds Q) : E := if p.1.1 = 0 then f₀.1 p.1.2 else f₁.1 p.1.2

/-- The gluing map is `f₀` on the end `0`. -/
theorem glue_zero {q : Q} (h : ((0, q) : I × Q) ∈ cylEnds Q) :
    glue f₀ f₁ ⟨((0, q) : I × Q), h⟩ = f₀.1 q := ite_eq_left rfl

/-- The gluing map is `f₁` on the end `1`. -/
theorem glue_one {q : Q} (h : ((1, q) : I × Q) ∈ cylEnds Q) :
    glue f₀ f₁ ⟨((1, q) : I × Q), h⟩ = f₁.1 q := ite_eq_right one_ne_zero

/-- The gluing map is continuous. -/
theorem continuous_glue : Continuous (glue f₀ f₁) := by
  have h2 : Continuous fun p : cylEnds Q ↦ p.1.2 :=
    (continuous_snd (X := I) (Y := Q)).comp continuous_subtype_val
  have h1 : Continuous fun p : cylEnds Q ↦ p.1.1 :=
    (continuous_fst (X := I) (Y := Q)).comp continuous_subtype_val
  have hc : IsClosed {p : cylEnds Q | p.1.1 = 0} := isClosed_singleton.preimage h1
  have ho : IsClosed {p : cylEnds Q | p.1.1 = 0}ᶜ := by
    have : {p : cylEnds Q | p.1.1 = 0}ᶜ = {p : cylEnds Q | p.1.1 = 1} := by
      ext p
      refine ⟨fun h ↦ p.2.resolve_left h, fun h h' ↦ ?_⟩
      exact zero_ne_one (h'.symm.trans h)
    rw [this]
    exact isClosed_singleton.preimage h1
  have hcl : IsClopen {p : cylEnds Q | p.1.1 = 0} := ⟨hc, isClosed_compl_iff.1 ho⟩
  exact (f₀.1.continuous.comp h2).if (fun p hp ↦ by
    rw [hcl.frontier_eq] at hp; exact hp.elim) (f₁.1.continuous.comp h2)

/-- The gluing map of two equivariant maps is equivariant. -/
theorem isEquivariantGluing : AdjunctionSpace.IsEquivariantGluing G (cylEnds Q) (glue f₀ f₁) where
  smul_mem _ _ h := h
  map_smul g p := by
    obtain ⟨⟨t, q⟩, h⟩ := p
    unfold glue
    change (if t = 0 then f₀.1 (g • q) else f₁.1 (g • q)) = g • if t = 0 then f₀.1 q else f₁.1 q
    split_ifs
    exacts [f₀.2 g q, f₁.2 g q]

end HoCoeq

/-- The **homotopy coequalizer** of the `G`-maps `f₀, f₁ : Q → E`. -/
def HoCoeq (f₀ f₁ : GMap G Q E) : Type u := AdjunctionSpace (cylEnds Q) (HoCoeq.glue f₀ f₁)

namespace HoCoeq

variable (f₀ f₁ : GMap G Q E)

instance : TopologicalSpace (HoCoeq f₀ f₁) :=
  inferInstanceAs (TopologicalSpace (AdjunctionSpace _ _))

instance : MulAction G (HoCoeq f₀ f₁) := AdjunctionSpace.mulAction (isEquivariantGluing f₀ f₁)

instance [TopologicalSpace G] [LocallyCompactSpace G] [ContinuousSMul G Q] [ContinuousSMul G E] :
    ContinuousSMul G (HoCoeq f₀ f₁) :=
  AdjunctionSpace.continuousSMul (isEquivariantGluing f₀ f₁)

/-- The inclusion of `E`. -/
def base : GMap G E (HoCoeq f₀ f₁) := ⟨⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩,
  fun _ _ ↦ rfl⟩

/-- The map of the cylinder. -/
def cyl (p : I × Q) : HoCoeq f₀ f₁ := AdjunctionSpace.inl (X := GCyl Q) p

/-- The map of the cylinder into the homotopy coequalizer is continuous. -/
@[fun_prop]
theorem continuous_cyl : Continuous (cyl f₀ f₁) :=
  AdjunctionSpace.continuous_inl (X := GCyl Q)

/-- The map of the cylinder into the homotopy coequalizer is equivariant. -/
theorem cyl_smul (g : G) (t : I) (q : Q) : cyl f₀ f₁ (t, g • q) = g • cyl f₀ f₁ (t, q) := rfl

/-- On the end `0` the map of the cylinder is `f₀`. -/
theorem cyl_zero (q : Q) : cyl f₀ f₁ (0, q) = (base f₀ f₁).1 (f₀.1 q) :=
  (AdjunctionSpace.inl_eq_inr_of_mem (X := GCyl Q)
    (show ((0, q) : I × Q) ∈ cylEnds Q from .inl rfl)).trans
    (congrArg _ (glue_zero f₀ f₁ _))

/-- On the end `1` the map of the cylinder is `f₁`. -/
theorem cyl_one (q : Q) : cyl f₀ f₁ (1, q) = (base f₀ f₁).1 (f₁.1 q) :=
  (AdjunctionSpace.inl_eq_inr_of_mem (X := GCyl Q)
    (show ((1, q) : I × Q) ∈ cylEnds Q from .inr rfl)).trans
    (congrArg _ (glue_one f₀ f₁ _))

variable {f₀ f₁}

/-- Every point of the homotopy coequalizer lies in the image of the cylinder or of the base. -/
theorem cyl_or_base (z : HoCoeq f₀ f₁) :
    (∃ p, cyl f₀ f₁ p = z) ∨ ∃ e, (base f₀ f₁).1 e = z := AdjunctionSpace.inl_or_inr z

/-- Families of functions on `HoCoeq f₀ f₁` with a locally compact parameter space are given by
families on `E` and on the cylinder. -/
theorem exists_desc {W : Type*} [TopologicalSpace W] [LocallyCompactSpace W] (e : W × E → Z)
    (c : W × (I × Q) → Z) (he : Continuous e) (hc : Continuous c)
    (h₀ : ∀ w q, c (w, (0, q)) = e (w, f₀.1 q)) (h₁ : ∀ w q, c (w, (1, q)) = e (w, f₁.1 q))
    (heG : ∀ (g : G) w x, e (w, g • x) = g • e (w, x))
    (hcG : ∀ (g : G) w t q, c (w, (t, g • q)) = g • c (w, (t, q))) :
    ∃ F : C(W × HoCoeq f₀ f₁, Z), (∀ (g : G) w z, F (w, g • z) = g • F (w, z)) ∧
      (∀ w x, F (w, (base f₀ f₁).1 x) = e (w, x)) ∧ ∀ w p, F (w, cyl f₀ f₁ p) = c (w, p) := by
  have hg : ∀ w (a : cylEnds Q), c (w, a.1) = e (w, glue f₀ f₁ a) := by
    rintro w ⟨⟨t, q⟩, h⟩
    obtain rfl | rfl : t = 0 ∨ t = 1 := h
    · exact (h₀ w q).trans (congrArg (fun x ↦ e (w, x)) (glue_zero f₀ f₁ _).symm)
    · exact (h₁ w q).trans (congrArg (fun x ↦ e (w, x)) (glue_one f₀ f₁ _).symm)
  let D (w : W) : C(AdjunctionSpace (cylEnds Q) (glue f₀ f₁), Z) :=
    AdjunctionSpace.desc ⟨fun p : GCyl Q ↦ c (w, p), hc.comp (Continuous.prodMk_right w)⟩
      ⟨fun x ↦ e (w, x), he.comp (Continuous.prodMk_right w)⟩ (hg w)
  refine ⟨⟨fun p ↦ D p.1 p.2, ?_⟩, fun g w z ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · exact AdjunctionSpace.continuous_prod_iff.2 ⟨hc, he⟩
  · exact AdjunctionSpace.desc_smul (isEquivariantGluing f₀ f₁) _ _ (hg w)
      (fun g p ↦ hcG g w p.1 p.2) (fun g x ↦ heG g w x) g z

/-- **Maps out of the homotopy coequalizer**: a map `e` on `E` and a homotopy `c` from `e f₀` to
`e f₁`. -/
theorem exists_map (e : GMap G E Z) (c : I × Q → Z) (hc : Continuous c)
    (h₀ : ∀ q, c (0, q) = e.1 (f₀.1 q)) (h₁ : ∀ q, c (1, q) = e.1 (f₁.1 q))
    (hcG : ∀ (g : G) t q, c (t, g • q) = g • c (t, q)) :
    ∃ F : GMap G (HoCoeq f₀ f₁) Z, (∀ x, F.1 ((base f₀ f₁).1 x) = e.1 x) ∧
      ∀ p, F.1 (cyl f₀ f₁ p) = c p := by
  obtain ⟨F, hG, he, hc'⟩ := exists_desc (W := Unit) (f₀ := f₀) (f₁ := f₁) (G := G)
    (fun p ↦ e.1 p.2) (fun p ↦ c p.2) (by fun_prop) (by fun_prop) (fun _ ↦ h₀) (fun _ ↦ h₁)
    (fun g _ ↦ e.2 g) fun g _ ↦ hcG g
  exact ⟨⟨F.comp ⟨fun z ↦ ((), z), by fun_prop⟩, fun g z ↦ hG g () z⟩, he (), hc' ()⟩

/-- **Homotopies out of the homotopy coequalizer.** -/
theorem isGHomotopic {φ ψ : C(HoCoeq f₀ f₁, Z)} (e : I × E → Z) (c : I × (I × Q) → Z)
    (he : Continuous e) (hc : Continuous c)
    (h₀ : ∀ u q, c (u, (0, q)) = e (u, f₀.1 q)) (h₁ : ∀ u q, c (u, (1, q)) = e (u, f₁.1 q))
    (heG : ∀ (g : G) u x, e (u, g • x) = g • e (u, x))
    (hcG : ∀ (g : G) u t q, c (u, (t, g • q)) = g • c (u, (t, q)))
    (hφe : ∀ x, φ ((base f₀ f₁).1 x) = e (0, x)) (hφc : ∀ p, φ (cyl f₀ f₁ p) = c (0, p))
    (hψe : ∀ x, ψ ((base f₀ f₁).1 x) = e (1, x)) (hψc : ∀ p, ψ (cyl f₀ f₁ p) = c (1, p)) :
    IsGHomotopic G φ ψ := by
  obtain ⟨F, hG, he', hc'⟩ := exists_desc e c he hc h₀ h₁ heG hcG
  refine ⟨F, hG, fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨p, rfl⟩ | ⟨x, rfl⟩ := cyl_or_base z
    exacts [(hc' 0 p).trans (hφc p).symm, (he' 0 x).trans (hφe x).symm]
  · obtain ⟨p, rfl⟩ | ⟨x, rfl⟩ := cyl_or_base z
    exacts [(hc' 1 p).trans (hψc p).symm, (he' 1 x).trans (hψe x).symm]

/-! ### Changing the target -/

/-- If `E` is dominated by `E'` through `i` and `r`, then the homotopy coequalizer of `f₀` and `f₁`
is dominated by the homotopy coequalizer of `i f₀` and `i f₁`. -/
theorem dominated_base (f₀ f₁ : GMap G Q E) (i : GMap G E E') (r : GMap G E' E)
    (h : IsGHomotopic G (r.1.comp i.1) (ContinuousMap.id E)) :
    GDominated G (HoCoeq f₀ f₁) (HoCoeq (i.comp f₀) (i.comp f₁)) := by
  obtain ⟨F, hFG, hF0, hF1⟩ := h
  let b := base f₀ f₁
  let α : I × Q → HoCoeq f₀ f₁ := fun p ↦ b.1 (F (p.1, f₀.1 p.2))
  let β : I × Q → HoCoeq f₀ f₁ := fun p ↦ b.1 (F (p.1, f₁.1 p.2))
  have hαγ (q : Q) : α (1, q) = cyl f₀ f₁ (0, q) :=
    (congrArg b.1 (hF1 _)).trans (cyl_zero f₀ f₁ q).symm
  have hβγ (q : Q) : β (1, q) = cyl f₀ f₁ (1, q) :=
    (congrArg b.1 (hF1 _)).trans (cyl_one f₀ f₁ q).symm
  have hT : Continuous (threePart α (cyl f₀ f₁) β) :=
    continuous_threePart (by fun_prop) (by fun_prop) (by fun_prop) hαγ hβγ
  have hTG := threePart_smul (G := G) (α := α) (γ := cyl f₀ f₁) (β := β)
    (fun g t q ↦ by simp only [α]; rw [f₀.2, hFG, b.2]) (cyl_smul f₀ f₁)
    (fun g t q ↦ by simp only [β]; rw [f₁.2, hFG, b.2])
  obtain ⟨J, hJe, hJc⟩ := exists_map (f₀ := f₀) (f₁ := f₁)
    ((base (i.comp f₀) (i.comp f₁)).comp i) (cyl (i.comp f₀) (i.comp f₁)) (by fun_prop)
    (cyl_zero _ _) (cyl_one _ _) (cyl_smul _ _)
  obtain ⟨R, hRe, hRc⟩ := exists_map (f₀ := i.comp f₀) (f₁ := i.comp f₁) (b.comp r)
    (fun p ↦ threePart α (cyl f₀ f₁) β (3 * (p.1 : ℝ) - 1, p.2))
    (hT.comp (by fun_prop)) (fun q ↦ by
      rw [threePart_of_le_zero (by norm_num), toI_of_le_zero (by norm_num)]
      exact congrArg b.1 (hF0 _)) (fun q ↦ by
      rw [threePart_of_one_le hβγ (by norm_num), toI_of_le_zero (by norm_num)]
      exact congrArg b.1 (hF0 _)) (fun g t q ↦ hTG g _ q)
  refine ⟨J, R, isGHomotopic (fun p ↦ b.1 (F p)) (fun p ↦ threePart α (cyl f₀ f₁) β
    ((1 - (p.1 : ℝ)) * (3 * (p.2.1 : ℝ) - 1) + p.1 * p.2.1, p.2.2)) (by fun_prop)
    (hT.comp (by fun_prop)) (fun u q ↦ ?_) (fun u q ↦ ?_) (fun g u x ↦ ?_)
    (fun g u t q ↦ hTG g _ q) (fun x ↦ ?_) (fun p ↦ ?_) (fun x ↦ ?_) fun p ↦ ?_⟩
  · have hu := u.2
    have h1 : (1 - (u : ℝ)) * (3 * ((0 : I) : ℝ) - 1) + u * ((0 : I) : ℝ) = u - 1 := by
      simp
    simp only [h1]
    rw [threePart_of_le_zero (by linarith [hu.2]), add_sub_cancel, toI_coe]
  · have hu := u.2
    have h1 : (1 - (u : ℝ)) * (3 * ((1 : I) : ℝ) - 1) + u * ((1 : I) : ℝ) = 2 - u := by
      simp; ring
    simp only [h1]
    rw [threePart_of_one_le hβγ (by linarith [hu.2]), sub_sub_cancel, toI_coe]
  · exact (congrArg b.1 (hFG g u x)).trans (b.2 g _)
  · change R.1 (J.1 _) = _
    rw [hJe]
    exact (hRe _).trans (congrArg b.1 (hF0 x).symm)
  · change R.1 (J.1 _) = _
    rw [hJc, hRc]
    simp
  · exact congrArg b.1 (hF1 x).symm
  · obtain ⟨t, q⟩ := p
    have h1 : (1 - ((1 : I) : ℝ)) * (3 * (t : ℝ) - 1) + ((1 : I) : ℝ) * (t : ℝ) = t := by simp
    simp only [h1]
    rw [threePart_of_mem hαγ t.2.1 t.2.2, toI_coe]
    rfl

/-! ### Changing the source -/

/-- The homotopy of the cylinder coordinate from `t ↦ 3t - 1`, cut off at `0` and `1`, to the
identity. -/
theorem isGHomotopic_cut {φ : C(HoCoeq f₀ f₁, HoCoeq f₀ f₁)}
    (he : ∀ x, φ ((base f₀ f₁).1 x) = (base f₀ f₁).1 x)
    (hc : ∀ t q, φ (cyl f₀ f₁ (t, q)) = cyl f₀ f₁ (toI (3 * (t : ℝ) - 1), q)) :
    IsGHomotopic G φ (ContinuousMap.id _) := by
  refine isGHomotopic (fun p ↦ (base f₀ f₁).1 p.2) (fun p ↦ cyl f₀ f₁
    (toI ((1 - (p.1 : ℝ)) * (toI (3 * (p.2.1 : ℝ) - 1) : ℝ) + p.1 * p.2.1), p.2.2)) (by fun_prop)
    (by fun_prop) (fun u q ↦ ?_) (fun u q ↦ ?_) (fun g _ x ↦ (base f₀ f₁).2 g x)
    (fun g u t q ↦ cyl_smul _ _ g _ q) he (fun p ↦ ?_) (fun _ ↦ rfl) fun p ↦ ?_
  · rw [← cyl_zero]
    congr 2
    rw [toI_of_le_zero (s := 3 * ((0 : I) : ℝ) - 1) (by simp)]
    exact toI_of_le_zero (by simp)
  · rw [← cyl_one]
    congr 2
    rw [toI_of_one_le (s := 3 * ((1 : I) : ℝ) - 1) (by simp; norm_num)]
    exact toI_of_one_le (by simp)
  · rw [hc]
    congr 2
    simp
  · change cyl f₀ f₁ p = _
    congr 1
    refine Prod.ext ?_ rfl
    simp

/-- Let `i : Q → Q'` and `r : Q' → Q` be `G`-maps with a homotopy `h` from `r i` to the identity.
Then `HoCoeq f₀ f₁` is dominated by `HoCoeq (f₀ r) (f₁ r)`. If `i r` is the identity and `h` is
constant on the image of `r`, then the two spaces are homotopy equivalent. -/
theorem dominated_source_aux (f₀ f₁ : GMap G Q E) (i : GMap G Q Q') (r : GMap G Q' Q)
    (F : C(I × Q, Q)) (hFG : ∀ (g : G) t q, F (t, g • q) = g • F (t, q))
    (hF0 : ∀ q, F (0, q) = r.1 (i.1 q)) (hF1 : ∀ q, F (1, q) = q) :
    GDominated G (HoCoeq f₀ f₁) (HoCoeq (f₀.comp r) (f₁.comp r)) ∧
    ((∀ q, i.1 (r.1 q) = q) → (∀ t q, F (t, r.1 q) = r.1 q) →
      GHomotopyEquivalent G (HoCoeq f₀ f₁) (HoCoeq (f₀.comp r) (f₁.comp r))) := by
  let b' := base (f₀.comp r) (f₁.comp r)
  let c' := cyl (f₀.comp r) (f₁.comp r)
  let α : I × Q → HoCoeq (f₀.comp r) (f₁.comp r) := fun p ↦ b'.1 (f₀.1 (F (σ p.1, p.2)))
  let β : I × Q → HoCoeq (f₀.comp r) (f₁.comp r) := fun p ↦ b'.1 (f₁.1 (F (σ p.1, p.2)))
  let γ : I × Q → HoCoeq (f₀.comp r) (f₁.comp r) := fun p ↦ c' (p.1, i.1 p.2)
  have hγ : Continuous γ := (continuous_cyl _ _).comp (by fun_prop)
  have hαγ (q : Q) : α (1, q) = γ (0, q) := by
    simp only [α, γ, unitInterval.symm_one, hF0]
    exact (cyl_zero _ _ _).symm
  have hβγ (q : Q) : β (1, q) = γ (1, q) := by
    simp only [β, γ, unitInterval.symm_one, hF0]
    exact (cyl_one _ _ _).symm
  have hT : Continuous (threePart α γ β) :=
    continuous_threePart (by fun_prop) hγ (by fun_prop) hαγ hβγ
  have hTG := threePart_smul (G := G) (α := α) (γ := γ) (β := β)
    (fun g t q ↦ by simp only [α]; rw [hFG, f₀.2, b'.2])
    (fun g t q ↦ by simp only [γ]; rw [i.2]; rfl)
    (fun g t q ↦ by simp only [β]; rw [hFG, f₁.2, b'.2])
  obtain ⟨R, hRe, hRc⟩ := exists_map (f₀ := f₀.comp r) (f₁ := f₁.comp r) (base f₀ f₁)
    (fun p ↦ cyl f₀ f₁ (p.1, r.1 p.2)) (by fun_prop) (fun q ↦ cyl_zero _ _ _)
    (fun q ↦ cyl_one _ _ _) (fun g t q ↦ by simp only [r.2]; rfl)
  obtain ⟨J, hJe, hJc⟩ := exists_map (f₀ := f₀) (f₁ := f₁) b'
    (fun p ↦ threePart α γ β (3 * (p.1 : ℝ) - 1, p.2)) (hT.comp (by fun_prop)) (fun q ↦ by
      rw [threePart_of_le_zero (by norm_num), toI_of_le_zero (by norm_num)]
      simp only [α, unitInterval.symm_zero, hF1]) (fun q ↦ by
      rw [threePart_of_one_le hβγ (by norm_num), toI_of_le_zero (by norm_num)]
      simp only [β, unitInterval.symm_zero, hF1]) (fun g t q ↦ hTG g _ q)
  -- the composition on `HoCoeq f₀ f₁`
  let α₁ : I × (I × Q) → HoCoeq f₀ f₁ := fun p ↦
    (base f₀ f₁).1 (f₀.1 (F (max (σ p.1) p.2.1, p.2.2)))
  let β₁ : I × (I × Q) → HoCoeq f₀ f₁ := fun p ↦
    (base f₀ f₁).1 (f₁.1 (F (max (σ p.1) p.2.1, p.2.2)))
  let γ₁ : I × (I × Q) → HoCoeq f₀ f₁ := fun p ↦ cyl f₀ f₁ (p.1, F p.2)
  have hαγ₁ (q : I × Q) : α₁ (1, q) = γ₁ (0, q) := by
    simp only [α₁, γ₁, unitInterval.symm_one, max_eq_right (unitInterval.nonneg' (t := q.1))]
    exact (cyl_zero _ _ _).symm
  have hβγ₁ (q : I × Q) : β₁ (1, q) = γ₁ (1, q) := by
    simp only [β₁, γ₁, unitInterval.symm_one, max_eq_right (unitInterval.nonneg' (t := q.1))]
    exact (cyl_one _ _ _).symm
  have hT₁ : Continuous (threePart α₁ γ₁ β₁) :=
    continuous_threePart (by fun_prop) (by fun_prop) (by fun_prop) hαγ₁ hβγ₁
  obtain ⟨C, hCe, hCc⟩ := exists_map (f₀ := f₀) (f₁ := f₁) (base f₀ f₁)
    (fun p ↦ cyl f₀ f₁ (toI (3 * (p.1 : ℝ) - 1), p.2)) (by fun_prop) (fun q ↦ by
      simp only [toI_of_le_zero (s := 3 * ((0 : I) : ℝ) - 1) (by simp)]
      exact cyl_zero _ _ _) (fun q ↦ by
      simp only [toI_of_one_le (s := 3 * ((1 : I) : ℝ) - 1) (by simp; norm_num)]
      exact cyl_one _ _ _) (fun g t q ↦ cyl_smul _ _ g _ q)
  have hRJ : IsGHomotopic G (R.1.comp J.1) (ContinuousMap.id _) := by
    refine IsGHomotopic.trans (ψ := C.1) (isGHomotopic (fun p ↦ (base f₀ f₁).1 p.2)
      (fun p ↦ threePart α₁ γ₁ β₁ (3 * (p.2.1 : ℝ) - 1, (p.1, p.2.2))) (by fun_prop)
      (hT₁.comp (by fun_prop)) (fun u q ↦ ?_) (fun u q ↦ ?_) (fun g _ x ↦ (base f₀ f₁).2 g x)
      (fun g u t q ↦ ?_) (fun x ↦ ?_) (fun p ↦ ?_) hCe fun p ↦ ?_)
      (isGHomotopic_cut hCe fun t q ↦ hCc (t, q))
    · simp only
      rw [threePart_of_le_zero (by norm_num), toI_of_le_zero (by norm_num)]
      simp only [α₁, unitInterval.symm_zero, max_eq_left (unitInterval.le_one' (t := u)), hF1]
    · simp only
      rw [threePart_of_one_le hβγ₁ (by norm_num), toI_of_le_zero (by norm_num)]
      simp only [β₁, unitInterval.symm_zero, max_eq_left (unitInterval.le_one' (t := u)), hF1]
    · simp only [threePart]
      split_ifs
      · simp only [α₁]; rw [hFG, f₀.2, (base f₀ f₁).2]
      · simp only [γ₁]; rw [hFG]; rfl
      · simp only [β₁]; rw [hFG, f₁.2, (base f₀ f₁).2]
    · change R.1 (J.1 _) = _
      rw [hJe]
      exact hRe x
    · change R.1 (J.1 _) = _
      rw [hJc]
      simp only [threePart]
      split_ifs
      · simp only [α, α₁, max_eq_left (unitInterval.nonneg' (t := σ _))]
        exact hRe _
      · simp only [γ, γ₁, hF0]
        exact hRc _
      · simp only [β, β₁, max_eq_left (unitInterval.nonneg' (t := σ _))]
        exact hRe _
    · obtain ⟨t, q⟩ := p
      rw [hCc]
      simp only [threePart]
      split_ifs with h1 h2
      · simp only [α₁, max_eq_right (unitInterval.le_one' (t := σ _)), hF1]
        rw [toI_of_le_zero h1]
        exact cyl_zero _ _ _
      · simp only [γ₁, hF1]
      · simp only [β₁, max_eq_right (unitInterval.le_one' (t := σ _)), hF1]
        rw [toI_of_one_le (not_le.1 h2).le]
        exact cyl_one _ _ _
  refine ⟨⟨J, R, hRJ⟩, fun hir hF ↦ ⟨J, R, hRJ, ?_⟩⟩
  refine isGHomotopic_cut (fun x ↦ ?_) fun t q ↦ ?_
  · change J.1 (R.1 _) = _
    rw [hRe]
    exact hJe x
  · change J.1 (R.1 _) = _
    rw [hRc, hJc]
    simp only [threePart]
    split_ifs with h1 h2
    · simp only [α, hF]
      rw [toI_of_le_zero h1]
      exact (cyl_zero _ _ _).symm
    · simp only [γ, hir]
      rfl
    · simp only [β, hF]
      rw [toI_of_one_le (not_le.1 h2).le]
      exact (cyl_one _ _ _).symm

/-- If `Q` is dominated by `Q'` through `i` and `r`, then the homotopy coequalizer of `f₀` and `f₁`
is dominated by the homotopy coequalizer of `f₀ r` and `f₁ r`. -/
theorem dominated_source (f₀ f₁ : GMap G Q E) (i : GMap G Q Q') (r : GMap G Q' Q)
    (h : IsGHomotopic G (r.1.comp i.1) (ContinuousMap.id Q)) :
    GDominated G (HoCoeq f₀ f₁) (HoCoeq (f₀.comp r) (f₁.comp r)) := by
  obtain ⟨F, hFG, hF0, hF1⟩ := h
  exact (dominated_source_aux f₀ f₁ i r F hFG hF0 hF1).1

/-- **Homotopy invariance**: homotopic pairs of maps have homotopy equivalent homotopy
coequalizers. -/
theorem gHomotopyEquivalent_of_homotopic {f₀ f₁ f₀' f₁' : GMap G Q E}
    (h₀ : IsGHomotopic G f₀.1 f₀'.1) (h₁ : IsGHomotopic G f₁.1 f₁'.1) :
    GHomotopyEquivalent G (HoCoeq f₀ f₁) (HoCoeq f₀' f₁') := by
  obtain ⟨K₀, hK₀G, hK₀0, hK₀1⟩ := h₀
  obtain ⟨K₁, hK₁G, hK₁0, hK₁1⟩ := h₁
  let k₀ : GMap G (GCyl Q) E := ⟨⟨fun p ↦ K₀ (p.1, p.2), K₀.continuous⟩, fun g p ↦ hK₀G g p.1 p.2⟩
  let k₁ : GMap G (GCyl Q) E := ⟨⟨fun p ↦ K₁ (p.1, p.2), K₁.continuous⟩, fun g p ↦ hK₁G g p.1 p.2⟩
  let ι (t : I) : GMap G Q (GCyl Q) :=
    ⟨⟨fun q ↦ ((t, q) : I × Q), Continuous.prodMk_right (X := I) t⟩, fun _ _ ↦ rfl⟩
  let pr : GMap G (GCyl Q) Q := ⟨⟨fun p ↦ p.2, continuous_snd (X := I)⟩, fun _ _ ↦ rfl⟩
  have hm (a : I × (I × Q) → I) (ha : Continuous a) :
      Continuous (X := I × (I × Q)) (Y := I × Q) fun p ↦ (a p, p.2.2) :=
    ha.prodMk (continuous_snd.comp continuous_snd)
  have e₀ := (dominated_source_aux k₀ k₁ pr (ι 0)
    ⟨fun p ↦ ((p.1 * p.2.1, p.2.2) : I × Q), hm (fun p ↦ p.1 * p.2.1) (by fun_prop)⟩
    (fun _ _ _ ↦ rfl)
    (fun q ↦ Prod.ext (zero_mul _) rfl) fun q ↦ Prod.ext (one_mul _) rfl).2
    (fun _ ↦ rfl) fun t q ↦ Prod.ext (mul_zero _) rfl
  have e₁ := (dominated_source_aux k₀ k₁ pr (ι 1)
    ⟨fun p ↦ ((max (σ p.1) p.2.1, p.2.2) : I × Q),
      hm (fun p ↦ max (σ p.1) p.2.1) (by fun_prop)⟩ (fun _ _ _ ↦ rfl)
    (fun q ↦ Prod.ext ((congrArg (max · _) unitInterval.symm_zero).trans
      (max_eq_left unitInterval.le_one')) rfl)
    fun q ↦ Prod.ext ((congrArg (max · _) unitInterval.symm_one).trans
      (max_eq_right unitInterval.nonneg')) rfl).2
    (fun _ ↦ rfl) fun t q ↦ Prod.ext (max_eq_right unitInterval.le_one') rfl
  have h1 : k₀.comp (ι 0) = f₀ := Subtype.ext (ContinuousMap.ext hK₀0)
  have h2 : k₁.comp (ι 0) = f₁ := Subtype.ext (ContinuousMap.ext hK₁0)
  have h3 : k₀.comp (ι 1) = f₀' := Subtype.ext (ContinuousMap.ext hK₀1)
  have h4 : k₁.comp (ι 1) = f₁' := Subtype.ext (ContinuousMap.ext hK₁1)
  rw [h1, h2] at e₀
  rw [h3, h4] at e₁
  exact e₀.symm.trans e₁

end HoCoeq

end TopComb
