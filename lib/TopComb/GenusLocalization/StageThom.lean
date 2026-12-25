module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeGysin
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.SphereQuotients
public import TopComb.StageLocalization.SmoothTubes
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass

/-!
# Thom classes of circle vector bundles over the associated spaces

Let `E` be a real vector bundle of rank `k > 0` over `N`, with an action of the circle on its total
space `T` that preserves the set `T₀` of nonzero vectors, and let `S` be a path connected circle
space with an equivariant map to `ES¹`, for example an odd sphere. The relative Gysin sequence of
the free circle space `S × T` shows that the restriction to a fibre is an isomorphism

`H^k(S ×_{S¹} T, S ×_{S¹} T₀) ≅ H^k(T, T₀)`.

So a Thom class of `E` extends to a class of the pair of associated spaces, and a class of this pair
is determined by its restriction to `(T, T₀)`.

* `TopComb.GenusLocalization.bijective_relProj`: the pullback to the free circle space in the lowest
  degree;
* `TopComb.GenusLocalization.bijective_supportPull_fiberIncl`: the restriction to the fibre.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Bundle Module
open TopComb.PairLocalization (R rel)
open TopComb.RelativeDouble (pair pairMap orbitSet relCup rel_rel mapsTo_orbitSet)

namespace TopComb.GenusLocalization

open StageLocalization CircleNumeration

variable (K : Type) [CommRing K]

local notation "𝕜" => (ModuleCat.of K K)

section Gysin

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
  (B : SubMulAction Circle P)

include l hl

/-- If the groups `H^j(P, B)` of a pair of free circle spaces vanish for `j < k`, then so do the
groups `H^j(P/S¹, B/S¹)`. -/
theorem relOrbit_eq_zero {k : ℕ} (h : ∀ j < k, ∀ x : R 𝕜 (pair (B : Set P)) j, x = 0) (j : ℕ)
    (hj : j < k) (y : R 𝕜 (pair (orbitSet B)) j) : y = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · exact injective_relProj 𝕜 l hl B h2 ((h j hj _).trans (map_zero _).symm)
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨z, rfl⟩ := (exact_relCup_relProj 𝕜 l hl B p (2 + p) rfl y).1 (h _ hj _)
      rw [ih p (by omega) (by omega) z, map_zero]

/-- **The lowest degree.** If the groups `H^j(P, B)` of a pair of free circle spaces vanish for
`j < k`, `k > 0`, then `H^k(P/S¹, B/S¹) → H^k(P, B)` is bijective. -/
theorem bijective_relProj {k : ℕ} (hk : 0 < k)
    (h : ∀ j < k, ∀ x : R 𝕜 (pair (B : Set P)) j, x = 0) :
    Function.Bijective (relProj 𝕜 B k) := by
  constructor
  · rcases Nat.lt_or_ge k 2 with h2 | h2
    · exact injective_relProj 𝕜 l hl B h2
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h2
      refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
      obtain ⟨z, rfl⟩ := (exact_relCup_relProj 𝕜 l hl B p (2 + p) rfl y).1 hy
      rw [relOrbit_eq_zero K l hl B h p (by omega) z, map_zero]
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact fun x ↦ (exact_relProj_relativeGysin 𝕜 l hl B (p + 1) p rfl x).1
      (relOrbit_eq_zero K l hl B h p (Nat.lt_succ_self p) _)

end Gysin

/-! ### Maps of pairs -/

section Pairs

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {A : Set X}
  {B : Set Y} {C : Set Z}

/-- The pullbacks of relative classes are functorial. -/
theorem rel_comp_eq {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hf : MapsTo f A B)
    (hg : MapsTo g B C) (hh : MapsTo h A C) (e : ∀ x, g (f x) = h x) (n : ℕ)
    (x : R 𝕜 (pair C) n) :
    rel 𝕜 (pairMap f hf) n (rel 𝕜 (pairMap g hg) n x) = rel 𝕜 (pairMap h hh) n x := by
  have he : pairMap f hf ≫ pairMap g hg = pairMap h hh :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (TopCat.ext e)
  rw [rel_rel, he]

/-- The identity map induces the identity. -/
theorem rel_eq_self {f : C(X, X)} (hf : MapsTo f A A) (e : ∀ x, f x = x) (n : ℕ)
    (x : R 𝕜 (pair A) n) : rel 𝕜 (pairMap f hf) n x = x := by
  obtain rfl : f = ContinuousMap.id X := ContinuousMap.ext e
  have he : pairMap (ContinuousMap.id X) hf = 𝟙 (pair A) := TopPair.ofSubsetMap_id _
  rw [he]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id (R := 𝕜) (k := K) (M := 𝕜)
    (pair A) n) x

/-- Homeomorphisms of pairs induce isomorphisms. -/
theorem bijective_rel_of_inverse {f : C(X, Y)} {g : C(Y, X)} (hf : MapsTo f A B)
    (hg : MapsTo g B A) (h : ∀ x, g (f x) = x) (h' : ∀ y, f (g y) = y) (n : ℕ) :
    Function.Bijective (rel 𝕜 (pairMap f hf) n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨rel 𝕜 (pairMap g hg) n, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [rel_comp_eq K hg hf (h := f.comp g) (hf.comp hg) fun _ ↦ rfl]
    exact rel_eq_self K _ h' n x
  · rw [rel_comp_eq K hf hg (h := g.comp f) (hg.comp hf) fun _ ↦ rfl]
    exact rel_eq_self K _ h n x

/-- Homotopic maps of pairs induce the same map. -/
theorem rel_eq_of_homotopy_pairs {f g : C(X, Y)} (hf : MapsTo f A B) (hg : MapsTo g A B)
    (W : f.Homotopy g) (hW : ∀ t, ∀ x ∈ A, W (t, x) ∈ B) (n : ℕ) (x : R 𝕜 (pair B) n) :
    rel 𝕜 (pairMap f hf) n x = rel 𝕜 (pairMap g hg) n x :=
  ConcreteCategory.congr_hom ((TopPair.ofSubsetHomotopy (X := TopCat.of X) (Y := TopCat.of Y)
    (B := A) (B' := B) (g₀ := TopCat.ofHom f) (g₁ := TopCat.ofHom g) W
    hW).congr_singularCohomologyMap 𝕜 K 𝕜 n) x

end Pairs

/-! ### The product with a path connected space -/

section Product

variable {S N : Type} [TopologicalSpace S] [TopologicalSpace N] {F : Type}
  [NormedAddCommGroup F] {E : N → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {T : Type} [TopologicalSpace T] (e : T ≃ₜ TotalSpace F E) {U : Set T}

variable (S N) in
/-- The projection `S × N → N`. -/
abbrev sndMap : C(S × N, N) := ContinuousMap.snd

/-- The product of a space `S` with the total space of a vector bundle over `N` is the total space
of the pullback of the bundle to `S × N`. -/
def prodTotal : C(TotalSpace F (sndMap S N *ᵖ E), S × T) where
  toFun v := (v.proj.1, e.symm (Bundle.Pullback.lift _ v))
  continuous_toFun := (continuous_fst.comp (FiberBundle.continuous_proj F _)).prodMk
    (e.symm.continuous.comp (Pullback.continuous_lift F E (sndMap S N)))

/-- The inverse of the map of total spaces. -/
def prodTotalInv : C(S × T, TotalSpace F (sndMap S N *ᵖ E)) where
  toFun p := ⟨(p.1, (e p.2).proj), (e p.2).2⟩
  continuous_toFun := by
    refine (inducing_pullbackTotalSpaceEmbedding F E (sndMap S N)).continuous_iff.2 ?_
    exact (continuous_fst.prodMk ((FiberBundle.continuous_proj F E).comp
      (e.continuous.comp continuous_snd))).prodMk (e.continuous.comp continuous_snd)

variable (S) in
/-- The inclusion `x ↦ (s, x)`. -/
def sliceMap (T : Type) [TopologicalSpace T] (s : S) : C(T, S × T) := ⟨fun x ↦ (s, x), by fun_prop⟩

variable (S U) in
theorem mapsTo_sliceMap (s : S) : MapsTo (sliceMap S T s) U {p : S × T | p.2 ∈ U} := fun _ h ↦ h

variable (hU : ∀ x, x ∈ U ↔ (e x).2 ≠ 0)

include hU

theorem mapsTo_prodTotal : MapsTo (prodTotal e (S := S)) (zeroSectionCompl F _)
    {p : S × T | p.2 ∈ U} := fun v hv ↦ (hU _).2 (by
  change (e (e.symm (Bundle.Pullback.lift _ v))).2 ≠ 0
  rw [e.apply_symm_apply]
  have h : v.2 ≠ 0 := mem_zeroSectionCompl.1 hv
  exact h)

omit hU in
/-- The two maps of total spaces are inverse to each other. -/
theorem prodTotalInv_prodTotal (v : TotalSpace F (sndMap S N *ᵖ E)) :
    prodTotalInv e (prodTotal e v) = v := by
  have key (w : TotalSpace F E) (hw : w = Bundle.Pullback.lift _ v) :
      (⟨(v.proj.1, w.proj), w.2⟩ : TotalSpace F (sndMap S N *ᵖ E)) = v := by
    subst hw
    rfl
  exact key _ (e.apply_symm_apply _)

/-- The relative cohomology of `(S × T, S × T₀)` is that of the pullback of the bundle. -/
theorem bijective_rel_prodTotal (n : ℕ) :
    Function.Bijective (rel 𝕜 (pairMap (prodTotal e (S := S)) (mapsTo_prodTotal e hU)) n) :=
  bijective_rel_of_inverse K _ (g := prodTotalInv e)
    (fun _ hp ↦ mem_zeroSectionCompl.2 ((hU _).1 hp)) (prodTotalInv_prodTotal e)
    (fun p ↦ Prod.ext rfl (e.symm_apply_apply p.2)) n

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ b, Module ℝ (E b)] [VectorBundle ℝ F E]

/-- The relative cohomology of the product with a vector bundle vanishes below the rank. -/
theorem rel_prod_eq_zero {j : ℕ} (hj : j < finrank ℝ F)
    (x : R 𝕜 (pair {p : S × T | p.2 ∈ U}) j) : x = 0 := by
  refine (bijective_rel_prodTotal K e hU j).1 ?_
  have h := isZero_singularCohomology_thomPair (F := F) (E := (sndMap S N *ᵖ E)) 𝕜 𝕜 hj
  exact (ModuleCat.subsingleton_of_isZero h).elim _ _

/-- **The restriction to a slice.** For a path connected space `S` the restriction
`H^k(S × T, S × T₀) → H^k(T, T₀)` to a slice is bijective in the degree of the rank. -/
theorem bijective_rel_slice [PathConnectedSpace S] (s : S) :
    Function.Bijective
      (rel 𝕜 (pairMap (sliceMap S T s) (mapsTo_sliceMap S U s)) (finrank ℝ F)) := by
  constructor
  · intro x y hxy
    refine (bijective_rel_prodTotal K e hU _).1 (singularCohomology_thomPair_ext fun b ↦ ?_)
    -- the restrictions to the slices over all points of `S` agree
    have h (t : S) : rel 𝕜 (pairMap (sliceMap S T t) (mapsTo_sliceMap S U t)) (finrank ℝ F) x =
        rel 𝕜 (pairMap (sliceMap S T t) (mapsTo_sliceMap S U t)) (finrank ℝ F) y := by
      let γ := PathConnectedSpace.somePath s t
      let W : (sliceMap S T s).Homotopy (sliceMap S T t) :=
        { toFun := fun p ↦ (γ p.1, p.2)
          continuous_toFun := by fun_prop
          map_zero_left := fun x ↦ Prod.ext γ.source rfl
          map_one_left := fun x ↦ Prod.ext γ.target rfl }
      have hW (z : R 𝕜 (pair {p : S × T | p.2 ∈ U}) (finrank ℝ F)) :=
        rel_eq_of_homotopy_pairs K (mapsTo_sliceMap S U s) (mapsTo_sliceMap S U t) W
          (fun _ _ h ↦ h) (finrank ℝ F) z
      rw [← hW, ← hW, hxy]
    let i : C(E b.2, T) := ⟨fun v ↦ e.symm ⟨b.2, v⟩,
      e.symm.continuous.comp (FiberBundle.continuous_totalSpaceMk F E b.2)⟩
    have hi : MapsTo i ({0}ᶜ : Set (E b.2)) U := fun v hv ↦ (hU _).2 (by
      change (e (e.symm ⟨b.2, v⟩)).2 ≠ 0
      rw [e.apply_symm_apply]
      exact hv)
    have hf (z : R 𝕜 (pair {p : S × T | p.2 ∈ U}) (finrank ℝ F)) :
        TopPair.singularCohomologyMap (fiberThomPairMap F (sndMap S N *ᵖ E) b) (finrank ℝ F)
          (rel 𝕜 (pairMap (prodTotal e (S := S)) (mapsTo_prodTotal e hU)) (finrank ℝ F) z) =
        rel 𝕜 (pairMap i hi) (finrank ℝ F) (rel 𝕜 (pairMap (sliceMap S T b.1)
          (mapsTo_sliceMap S U b.1)) (finrank ℝ F) z) := by
      refine .trans ?_ (rel_comp_eq K hi (mapsTo_sliceMap S U b.1)
        (h := (sliceMap S T b.1).comp i) (fun v hv ↦ hi hv) (fun _ ↦ rfl) _ z).symm
      refine (rel_rel (M := 𝕜) (fiberThomPairMap F (sndMap S N *ᵖ E) b) _ _ z).trans ?_
      refine congrArg (fun f ↦ rel 𝕜 f (finrank ℝ F) z) (TopPair.hom_ext_of_fst _
        (TopCat.ext fun v ↦ ?_))
      refine .trans ?_ (TopPair.ofSubsetMap_fst_apply _ _ _).symm
      exact (TopPair.ofSubsetMap_fst_apply _ _ _).trans
        (congrArg (prodTotal e (S := S)) (fiberThomPairMap_fst_apply F _ b v))
    exact (hf x).trans ((congrArg _ (h b.1)).trans (hf y).symm)
  · intro x
    refine ⟨rel 𝕜 (pairMap (B := {p : S × T | p.2 ∈ U}) (B' := U) (ContinuousMap.snd : C(S × T, T))
      fun _ h ↦ h) (finrank ℝ F) x, ?_⟩
    exact (rel_comp_eq K (mapsTo_sliceMap S U s) _ (h := ContinuousMap.id T) (fun _ h ↦ h)
      (fun _ ↦ rfl) _ x).trans (rel_eq_self K _ (fun _ ↦ rfl) _ x)

end Product

/-! ### The associated spaces -/

section Stage

variable {S N : Type} [TopologicalSpace S] [MulAction Circle S] [ContinuousSMul Circle S]
  [PathConnectedSpace S] (l : C(S, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
  [TopologicalSpace N] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : N → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {T : Type} [TopologicalSpace T] [MulAction Circle T] [ContinuousSMul Circle T]
  (e : T ≃ₜ TotalSpace F E) {A : Set T} (hA : ∀ x, x ∈ A ↔ (e x).2 = 0)
  {V : Set (Stage S T)} (hV : ∀ z : S × T, stageMk z ∈ V ↔ z.2 ∈ A)

include l hl e hA

/-- **Thom classes over the associated space.** Let `T` be the total space of a real vector bundle
of positive rank `k` with zero section `A`, with a circle action on `T` that preserves `A`. For a
path connected circle space `S` with an equivariant map to `ES¹`, the restriction to a fibre
`H^k(S ×_{S¹} T, S ×_{S¹} (T ∖ A)) → H^k(T, T ∖ A)` is bijective. -/
theorem bijective_supportPull_fiberIncl (hk : 0 < finrank ℝ F) (s : S) :
    Function.Bijective (supportPull (K := K) (A := A) (B := V) (fiberIncl T s)
      (fun _ h ↦ (hV _).1 h) (finrank ℝ F)) := by
  have hinv (g : Circle) (x : T) (hx : x ∉ A) : g • x ∉ A := fun h ↦ hx ((hV (s, x)).1 (by
    have h₁ : (stageMk (s, x) : Stage S T) = stageMk (g • s, g • x) :=
      (Quotient.sound ⟨g, rfl⟩ : (stageMk (g • s, g • x) : Stage S T) = stageMk (s, x)).symm
    rw [h₁]
    exact (hV _).2 h))
  let B : SubMulAction Circle (S × T) := ⟨{p | p.2 ∈ Aᶜ}, fun g p hp ↦ hinv g p.2 hp⟩
  have hU (x : T) : x ∈ Aᶜ ↔ (e x).2 ≠ 0 := not_congr (hA x)
  have hB : orbitSet B = Vᶜ := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩ h
      exact hp ((hV p).1 h)
    · induction z using Quotient.inductionOn with | _ p
      exact fun h ↦ ⟨p, fun h' ↦ h ((hV p).2 h'), rfl⟩
  have h₁ : MapsTo (ContinuousMap.id (Stage S T)) (orbitSet B) Vᶜ := fun x hx ↦ hB ▸ hx
  have h₂ : MapsTo (ContinuousMap.id (Stage S T)) Vᶜ (orbitSet B) := fun x hx ↦ hB.symm ▸ hx
  let L : C(S × T, MilnorJoin Circle) := l.comp ContinuousMap.fst
  have hL (g : Circle) (x : S × T) : L (g • x) = g • L x := hl g x.1
  have key := ((bijective_rel_slice K e hU s).comp (bijective_relProj K L hL B hk
    fun j hj x ↦ rel_prod_eq_zero K e hU hj x)).comp
      (bijective_rel_of_inverse K h₁ h₂ (fun _ ↦ rfl) (fun _ ↦ rfl) (finrank ℝ F))
  refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mp key
  refine (congrArg (rel 𝕜 (pairMap (sliceMap S T s) (mapsTo_sliceMap S Aᶜ s)) (finrank ℝ F))
    (rel_comp_eq K (mapsTo_orbitSet B) h₁ (h := ⟨Quotient.mk _, continuous_quotient_mk'⟩)
      (h₁.comp (mapsTo_orbitSet B)) (fun _ ↦ rfl) _ x)).trans ?_
  exact rel_comp_eq K (mapsTo_sliceMap S Aᶜ s) _ (h := fiberIncl T s)
    (mapsTo_compl_of_preimage _ fun _ h ↦ (hV _).1 h) (fun _ ↦ rfl) _ x

end Stage

end TopComb.GenusLocalization
