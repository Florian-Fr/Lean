module

public import TopComb.InvolutionSignature.OpenCovers

@[expose] public section

/-!
# The form of an involution on an open piece

Let `X` be an oriented manifold without boundary, `T` a map of `X` and `low`, `up` open sets with
`T(up) ⊆ low` such that the complement of `low ∪ up` is compact. The products `v ⌣ T^*w` of classes
`v, w ∈ Hᵐ(X, low; k)` have a value on the fundamental class along this complement
(`TopComb.InvolutionSignature.Piece.form`). The form is invariant under open embeddings that
preserve the orientation and commute with the maps
(`TopComb.InvolutionSignature.Piece.form_comap`), and the form of a disjoint union of open sets is
the sum of the forms (`TopComb.InvolutionSignature.Piece.quadIndex_form_add`).

So the form of an orientation preserving involution on cut data has the index of the sum of the
forms of the open sets that make up its invariant part
(`TopComb.InvolutionSignature.Cut.quadIndex_eq_add`).
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Module TopologicalSpace
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

section Extension

variable {k : Type} [CommRing k] {X U V : Type} [TopologicalSpace X] [TopologicalSpace U]
  [TopologicalSpace V] {n : ℕ} {ι : C(U, X)} {κ : C(V, X)}

omit [TopologicalSpace X] [TopologicalSpace U] in
theorem mapsTo_preimage' (f : U → X) (A : Set X) : MapsTo f (f ⁻¹' A) A := fun _ h ↦ h

/-- **Extension by zero**: let the disjoint open sets `U` and `V` cover `X`. A relative class of `U`
is the restriction of a class of `X` that vanishes on `V`. -/
theorem exists_extension (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ)
    (hc : range ι ∪ range κ = univ) (hd : Disjoint (range ι) (range κ)) {A : Set X}
    (hA : IsOpen A) (v : PairH k U (ι ⁻¹' A) n) :
    ∃ (B : Set X) (hAB : A ⊆ B) (_ : IsOpen B) (hB : ι ⁻¹' A ⊆ ι ⁻¹' B) (b : PairH k X B n),
      ι ⁻¹' B ⊆ ι ⁻¹' A ∧ range κ ⊆ B ∧
        res hB n (pairPull ι (mapsTo_preimage' ι B) n b) = v ∧
        pairPull ι (mapsTo_preimage' ι A) n (res hAB n b) = v ∧
        pairPull κ (mapsTo_preimage' κ A) n (res hAB n b) = 0 := by
  obtain ⟨K, hK⟩ : ∃ K, K = (A ∪ range κ)ᶜ := ⟨_, rfl⟩
  have hB : A ∪ range κ = Kᶜ := by rw [hK, compl_compl]
  have hAB : A ⊆ Kᶜ := hB ▸ subset_union_left
  have hκB : range κ ⊆ Kᶜ := hB ▸ subset_union_right
  have hBo : IsOpen Kᶜ := hB ▸ hA.union hκ.isOpen_range
  have hKι : K ⊆ range ι := fun x hx ↦
    ((hc ▸ mem_univ x : x ∈ range ι ∪ range κ)).resolve_right fun h ↦ hκB h hx
  have h : MapsTo ι (ι ⁻¹' A) Kᶜ := (mapsTo_preimage' ι A).mono_right hAB
  have h' : ∀ x, ι x ∉ K → x ∈ ι ⁻¹' A := by
    intro x hx
    have hx' : ι x ∈ A ∪ range κ := hB ▸ hx
    exact hx'.resolve_right fun h ↦ disjoint_left.1 hd (mem_range_self x) h
  obtain ⟨b, hb⟩ := (bijective_pairPull_of_isOpenEmbedding (k := k) hι
    (isOpen_compl_iff.1 hBo) hKι h h' n).2 v
  refine ⟨Kᶜ, hAB, hBo, h, b, h', hκB, ?_, ?_, ?_⟩
  · exact (res_pairPull ι (mapsTo_preimage' ι Kᶜ) h n b).trans hb
  · rw [pairPull_res]
    exact hb
  · rw [pairPull_res, pairPull_eq_zero _ fun x ↦ hκB (mem_range_self x)]
    rfl

end Extension

section Functional

variable {k : Type} [CommRing k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {X U V : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [TopologicalSpace U] [T2Space U] [ChartedSpace E U] [TopologicalSpace V] [T2Space V]
  [ChartedSpace E V] {n : ℕ} (o : HomologicalOrientation X E (n + 1)) (hn : finrank ℝ E = n + 1)
  {ι : C(U, X)} {κ : C(V, X)} {F F' : Set X}

/-- The functional for a smaller complement. -/
theorem endFunctional_res_of_subset (hF : IsCompact Fᶜ) (hF' : IsCompact F'ᶜ) (h : F ⊆ F')
    (a : PairH k X F' (n + 1)) :
    endFunctional o hn hF (res h (n + 1) a) = endFunctional o hn hF' a := by
  obtain ⟨K, rfl⟩ : ∃ K, F' = Kᶜ := ⟨F'ᶜ, (compl_compl F').symm⟩
  have hK : IsCompact K := (compl_compl K) ▸ hF'
  rw [endFunctional_res o hn hF hK h, ← endFunctional_res o hn hF' hK subset_rfl, res_self]

/-- **Locality**: for an open embedding with image containing the complement of `F`, the
functional of `X` is the functional of the open set. -/
theorem endFunctional_comap (hι : IsOpenEmbedding ι) (hF : IsCompact Fᶜ) (hFι : Fᶜ ⊆ range ι)
    (hF₁ : IsCompact (ι ⁻¹' F)ᶜ) (a : PairH k X F (n + 1)) :
    endFunctional (o.comap hι) hn hF₁ (pairPull ι (mapsTo_preimage' ι F) (n + 1) a) =
      endFunctional o hn hF a := by
  obtain ⟨K, rfl⟩ : ∃ K, F = Kᶜ := ⟨Fᶜ, (compl_compl F).symm⟩
  have hK : IsCompact K := (compl_compl K) ▸ hF
  have hKι : K ⊆ range ι := (compl_compl K) ▸ hFι
  have hK₁ : IsCompact (ι ⁻¹' K) := (compl_compl (ι ⁻¹' K)) ▸ hF₁
  have h₁ (b : PairH k U (ι ⁻¹' K)ᶜ (n + 1)) : endFunctional (o.comap hι) hn hF₁ b =
      pairEval ((o.comap hι).fundamentalClassOn hn hK₁) b := by
    refine Eq.trans ?_ (endFunctional_res (o.comap hι) hn hF₁ hK₁ subset_rfl b)
    exact congrArg _ (res_self _ _ b).symm
  have h₂ (b : PairH k X Kᶜ (n + 1)) :
      endFunctional o hn hF b = pairEval (o.fundamentalClassOn hn hK) b := by
    rw [← endFunctional_res o hn hF hK subset_rfl, res_self]
  refine (h₁ _).trans ((pairEval_pairPull ι _ _ a).trans ?_)
  rw [h₂]
  exact congrArg (fun w ↦ pairEval w a) (pairPush_fundamentalClassOn o hn hι hK hKι hK₁)

/-- **Additivity**: the functional of the union of two disjoint open sets is the sum of the
functionals. -/
theorem endFunctional_add (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ)
    (hc : range ι ∪ range κ = univ) (hd : Disjoint (range ι) (range κ)) (hFo : IsOpen F)
    (hF : IsCompact Fᶜ) (hF₁ : IsCompact (ι ⁻¹' F)ᶜ) (hF₂ : IsCompact (κ ⁻¹' F)ᶜ)
    (a : PairH k X F (n + 1)) :
    endFunctional o hn hF a =
      endFunctional (o.comap hι) hn hF₁ (pairPull ι (mapsTo_preimage' ι F) (n + 1) a) +
        endFunctional (o.comap hκ) hn hF₂ (pairPull κ (mapsTo_preimage' κ F) (n + 1) a) := by
  have key {U V : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U]
      [TopologicalSpace V] [T2Space V] [ChartedSpace E V] {ι : C(U, X)} {κ : C(V, X)}
      (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ) (hc : range ι ∪ range κ = univ)
      (hd : Disjoint (range ι) (range κ)) (hF₁ : IsCompact (ι ⁻¹' F)ᶜ) :
      ∃ b : PairH k X F (n + 1), pairPull ι (mapsTo_preimage' ι F) (n + 1) b =
          pairPull ι (mapsTo_preimage' ι F) (n + 1) a ∧
        pairPull κ (mapsTo_preimage' κ F) (n + 1) b = 0 ∧ endFunctional o hn hF b =
          endFunctional (o.comap hι) hn hF₁ (pairPull ι (mapsTo_preimage' ι F) (n + 1) a) := by
    obtain ⟨B, hFB, hB, hB₁, b, hιB, hκB, hb, hb₁, hb₂⟩ :=
      exists_extension hι hκ hc hd hFo (pairPull ι (mapsTo_preimage' ι F) (n + 1) a)
    have hB' : IsCompact Bᶜ := hF.of_isClosed_subset hB.isClosed_compl (compl_subset_compl.2 hFB)
    have hBι : Bᶜ ⊆ range ι := fun x hx ↦
      ((hc ▸ mem_univ x : x ∈ range ι ∪ range κ)).resolve_right fun h ↦ hx (hκB h)
    have hB₂ : IsCompact (ι ⁻¹' B)ᶜ := hF₁.of_isClosed_subset
      (hB.preimage ι.continuous).isClosed_compl (compl_subset_compl.2 hB₁)
    refine ⟨res hFB (n + 1) b, hb₁, hb₂, ?_⟩
    rw [endFunctional_res_of_subset o hn hF hB' hFB, ← hb,
      endFunctional_res_of_subset (o.comap hι) hn hF₁ hB₂ hB₁]
    exact (endFunctional_comap o hn hι hB' hBι hB₂ b).symm
  obtain ⟨b, hb₁, hb₂, hb⟩ := key hι hκ hc hd hF₁
  obtain ⟨b', hb₁', hb₂', hb'⟩ := key hκ hι ((union_comm _ _).trans hc) hd.symm hF₂
  have h : a - (b + b') = 0 := by
    refine eq_zero_of_pairPull_eq_zero hι hκ hd hc (mapsTo_preimage' ι F) (mapsTo_preimage' κ F)
      subset_rfl subset_rfl _ ?_ ?_
    · rw [map_sub, map_add, hb₁, hb₂', add_zero, sub_self]
    · rw [map_sub, map_add, hb₂, hb₁', zero_add, sub_self]
  rw [← hb, ← hb', ← map_add, ← sub_eq_zero, ← map_sub, h, map_zero]

end Functional

/-- **A piece of an involution**: a map `T` of `X` and open sets `low`, `up` with `T(up) ⊆ low` such
that the complement of `low ∪ up` is compact. -/
structure Piece (X : Type) [TopologicalSpace X] where
  /-- the map -/
  T : C(X, X)
  /-- the lower set -/
  low : Set X
  /-- the upper set -/
  up : Set X
  isOpen_low : IsOpen low
  isOpen_up : IsOpen up
  mapsTo_up : MapsTo T up low
  isCompact : IsCompact (low ∪ up)ᶜ

namespace Piece

variable {k : Type} [CommRing k] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {X U V : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [TopologicalSpace U] [T2Space U] [ChartedSpace E U] [TopologicalSpace V] [T2Space V]
  [ChartedSpace E V] {n m : ℕ} (o : HomologicalOrientation X E (n + 1))
  (hn : finrank ℝ E = n + 1) {ι : C(U, X)} {κ : C(V, X)} {T₁ : C(U, U)} {T₂ : C(V, V)}
  (P : Piece X)

/-- **The form of a piece**: `(v, w) ↦ ⟨v ⌣ T^*w, [X]⟩` on `Hᵐ(X, low; k)`. -/
def form (h : m + m = n + 1) : PairH k X P.low m →ₗ[k] PairH k X P.low m →ₗ[k] k :=
  ((relCup P.isOpen_low P.isOpen_up subset_rfl h).compl₂ (pairPull P.T P.mapsTo_up m)).compr₂
    (endFunctional o hn P.isCompact)

theorem form_apply (h : m + m = n + 1) (v w : PairH k X P.low m) :
    P.form o hn h v w = endFunctional o hn P.isCompact
      (relCup P.isOpen_low P.isOpen_up subset_rfl h v (pairPull P.T P.mapsTo_up m w)) := rfl

/-- The preimage of a piece under a map that commutes with the involutions. -/
@[simps]
def comap {X U : Type} [TopologicalSpace X] [TopologicalSpace U] (P : Piece X) (ι : C(U, X))
    (T₁ : C(U, U)) (hc : ∀ x, ι (T₁ x) = P.T (ι x))
    (hK : IsCompact (ι ⁻¹' (P.low ∪ P.up))ᶜ) : Piece U where
  T := T₁
  low := ι ⁻¹' P.low
  up := ι ⁻¹' P.up
  isOpen_low := P.isOpen_low.preimage ι.continuous
  isOpen_up := P.isOpen_up.preimage ι.continuous
  mapsTo_up x hx := by
    rw [mem_preimage, hc]
    exact P.mapsTo_up hx
  isCompact := hK

variable (hc₁ : ∀ x, ι (T₁ x) = P.T (ι x)) (hc₂ : ∀ x, κ (T₂ x) = P.T (κ x))
  (hK₁ : IsCompact (ι ⁻¹' (P.low ∪ P.up))ᶜ) (hK₂ : IsCompact (κ ⁻¹' (P.low ∪ P.up))ᶜ)

omit [T2Space X] [ChartedSpace E X] [T2Space U] [ChartedSpace E U] in
/-- The restriction of a product `v ⌣ T^*w`. -/
theorem pairPull_relCup_comap (h : m + m = n) (v w : PairH k X P.low m) :
    pairPull ι (mapsTo_preimage' ι (P.low ∪ P.up)) n
        (relCup P.isOpen_low P.isOpen_up subset_rfl h v (pairPull P.T P.mapsTo_up m w)) =
      relCup (P.comap ι T₁ hc₁ hK₁).isOpen_low (P.comap ι T₁ hc₁ hK₁).isOpen_up subset_rfl h
        (pairPull ι (mapsTo_preimage' ι P.low) m v)
        (pairPull T₁ (P.comap ι T₁ hc₁ hK₁).mapsTo_up m
          (pairPull ι (mapsTo_preimage' ι P.low) m w)) := by
  refine (pairPull_relCup (P.comap ι T₁ hc₁ hK₁).isOpen_low (P.comap ι T₁ hc₁ hK₁).isOpen_up
    subset_rfl P.isOpen_low P.isOpen_up subset_rfl h ι (mapsTo_preimage' ι P.low)
    (mapsTo_preimage' ι P.up) _ v _).trans (congrArg _ ?_)
  refine (pairPull_pairPull _ _ _ _ m w).trans
    (Eq.trans ?_ (pairPull_pairPull _ _ _ _ m w).symm)
  refine LinearMap.congr_fun (pairPull_congr ?_ _ _ m) w
  exact ContinuousMap.ext fun x ↦ (hc₁ x).symm

/-- **Invariance** of the form under open embeddings that preserve the orientation and commute with
the maps, if the image contains the complement of `low ∪ up`. -/
theorem form_comap (hι : IsOpenEmbedding ι) (hr : (P.low ∪ P.up)ᶜ ⊆ range ι)
    (h : m + m = n + 1) (v w : PairH k X P.low m) :
    (P.comap ι T₁ hc₁ hK₁).form (o.comap hι) hn h (pairPull ι (mapsTo_preimage' ι P.low) m v)
      (pairPull ι (mapsTo_preimage' ι P.low) m w) = P.form o hn h v w :=
  (congrArg _ (P.pairPull_relCup_comap hc₁ hK₁ h v w).symm).trans
    (endFunctional_comap o hn hι P.isCompact hr hK₁ _)

/-- **Additivity** of the form for a disjoint union of open sets. -/
theorem form_add (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ)
    (hc : range ι ∪ range κ = univ) (hd : Disjoint (range ι) (range κ)) (h : m + m = n + 1)
    (v w : PairH k X P.low m) : P.form o hn h v w =
      (P.comap ι T₁ hc₁ hK₁).form (o.comap hι) hn h (pairPull ι (mapsTo_preimage' ι P.low) m v)
          (pairPull ι (mapsTo_preimage' ι P.low) m w) +
        (P.comap κ T₂ hc₂ hK₂).form (o.comap hκ) hn h
          (pairPull κ (mapsTo_preimage' κ P.low) m v)
          (pairPull κ (mapsTo_preimage' κ P.low) m w) := by
  obtain ⟨c, hc₀⟩ : ∃ c, c = relCup P.isOpen_low P.isOpen_up subset_rfl h v
    (pairPull P.T P.mapsTo_up m w) := ⟨_, rfl⟩
  have h₁ := congrArg (endFunctional (o.comap hι) hn hK₁) (P.pairPull_relCup_comap hc₁ hK₁ h v w)
  have h₂ := congrArg (endFunctional (o.comap hκ) hn hK₂) (P.pairPull_relCup_comap hc₂ hK₂ h v w)
  have h₃ := endFunctional_add o hn hι hκ hc hd (P.isOpen_low.union P.isOpen_up) P.isCompact
    hK₁ hK₂ c
  rw [← hc₀] at h₁ h₂
  rw [form_apply, ← hc₀, h₃, h₁, h₂]
  rfl

omit [T2Space X] [ChartedSpace E X] [T2Space U] [ChartedSpace E U]
  [T2Space V] [ChartedSpace E V] in
/-- The relative classes of a disjoint union of open sets. -/
theorem bijective_prod (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ)
    (hc : range ι ∪ range κ = univ) (hd : Disjoint (range ι) (range κ)) {A : Set X}
    (hA : IsOpen A) (j : ℕ) : Function.Bijective
      ((pairPull (k := k) ι (mapsTo_preimage' ι A) (j + 1)).prod
        (pairPull κ (mapsTo_preimage' κ A) (j + 1))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun ⟨v, w⟩ ↦ ?_⟩
  · exact eq_zero_of_pairPull_eq_zero hι hκ hd hc _ _ subset_rfl subset_rfl a
      (congrArg Prod.fst ha) (congrArg Prod.snd ha)
  · obtain ⟨B, hB, -, -, b, -, -, -, hb₁, hb₂⟩ := exists_extension hι hκ hc hd hA v
    obtain ⟨B', hB', -, -, b', -, -, -, hb₁', hb₂'⟩ :=
      exists_extension hκ hι ((union_comm _ _).trans hc) hd.symm hA w
    refine ⟨res hB _ b + res hB' _ b', Prod.ext ?_ ?_⟩
    · exact (map_add _ _ _).trans (by rw [hb₁, hb₂', add_zero])
    · exact (map_add _ _ _).trans (by rw [hb₂, hb₁', zero_add])

/-- **Additivity of the index** for a disjoint union of open sets. -/
theorem quadIndex_form_add {j : ℕ} (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ)
    (hc : range ι ∪ range κ = univ) (hd : Disjoint (range ι) (range κ))
    (h : (j + 1) + (j + 1) = n + 1) [FiniteDimensional ℝ (PairH ℝ X P.low (j + 1))] :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (P.form (k := ℝ) o hn h)) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap
          ((P.comap ι T₁ hc₁ hK₁).form (k := ℝ) (o.comap hι) hn h)) +
        quadIndex (LinearMap.BilinMap.toQuadraticMap
          ((P.comap κ T₂ hc₂ hK₂).form (k := ℝ) (o.comap hκ) hn h)) := by
  let e := LinearEquiv.ofBijective _ (bijective_prod (k := ℝ) hι hκ hc hd P.isOpen_low j)
  have : FiniteDimensional ℝ (PairH ℝ U (P.comap ι T₁ hc₁ hK₁).low (j + 1) ×
    PairH ℝ V (P.comap κ T₂ hc₂ hK₂).low (j + 1)) := e.finiteDimensional
  have : FiniteDimensional ℝ (PairH ℝ U (P.comap ι T₁ hc₁ hK₁).low (j + 1)) :=
    Module.Finite.of_surjective (LinearMap.fst ℝ _ (PairH ℝ V (P.comap κ T₂ hc₂ hK₂).low (j + 1)))
      LinearMap.fst_surjective
  have : FiniteDimensional ℝ (PairH ℝ V (P.comap κ T₂ hc₂ hK₂).low (j + 1)) :=
    Module.Finite.of_surjective (LinearMap.snd ℝ (PairH ℝ U (P.comap ι T₁ hc₁ hK₁).low (j + 1)) _)
      LinearMap.snd_surjective
  rw [← quadIndex_prod]
  exact quadIndex_eq_of_linearEquiv e fun v ↦
    (P.form_add o hn hc₁ hc₂ hK₁ hK₂ hι hκ hc hd h v v).symm

end Piece

namespace Cut

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {X U V : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [TopologicalSpace U] [T2Space U] [ChartedSpace E U] [TopologicalSpace V] [T2Space V]
  [ChartedSpace E V] {n j : ℕ} (o : HomologicalOrientation X E (n + 1))
  (hn : finrank ℝ E = n + 1) {ι : C(U, X)} {κ : C(V, X)} {T₁ : C(U, U)} {T₂ : C(V, V)} (c : Cut X)

/-- The piece of cut data, with `low ∪ fin` and `T(low) ∪ fin`. -/
@[simps]
def piece {X : Type} [TopologicalSpace X] (c : Cut X) (hF : IsCompact c.finᶜ) : Piece X where
  T := c.T
  low := c.lowFin
  up := c.upFin
  isOpen_low := c.isOpen_lowFin
  isOpen_up := c.isOpen_upFin
  mapsTo_up := c.mapsTo_upFin
  isCompact := hF.of_isClosed_subset c.isOpen_both.isClosed_compl
    (compl_subset_compl.2 c.fin_subset_both)

omit [T2Space X] [ChartedSpace E X] [T2Space U] [ChartedSpace E U] [T2Space V] [ChartedSpace E V] in
/-- The compactness condition for the open sets that make up the invariant part. -/
theorem isCompact_preimage (hF : IsCompact c.finᶜ) (hι : IsOpenEmbedding ι)
    (hκ : IsOpenEmbedding κ) (hc : range ι ∪ range κ = c.part)
    (hd : Disjoint (range ι) (range κ)) :
    IsCompact (ι ⁻¹' ((c.piece hF).low ∪ (c.piece hF).up))ᶜ := by
  have h₁ : IsCompact (c.bothᶜ \ range κ) := (c.piece hF).isCompact.diff hκ.isOpen_range
  have h₂ : c.bothᶜ \ range κ ⊆ range ι := fun x hx ↦
    ((hc.symm ▸ c.compl_both_subset hx.1 : x ∈ range ι ∪ range κ)).resolve_right hx.2
  convert hι.isInducing.isCompact_preimage' h₁ h₂ using 1
  ext x
  exact ⟨fun hx ↦ ⟨hx, fun h ↦ disjoint_left.1 hd (mem_range_self x) h⟩, fun hx ↦ hx.1⟩

/-- **The form of the part is the form of a piece.** -/
theorem partForm_eq_form (h : (j + 1) + (j + 1) = n + 1) (hF : IsCompact c.finᶜ)
    [ChartedSpace E c.part] (hp : IsOpenEmbedding (inclMap c.part))
    (hK : IsCompact (inclMap c.part ⁻¹' ((c.piece hF).low ∪ (c.piece hF).up))ᶜ)
    (v w : PairH ℝ c.part (trace c.part c.lowFin) (j + 1)) :
    c.partForm h (endFunctional o hn hF) v w =
      ((c.piece hF).comap (inclMap c.part) c.partMap (fun _ ↦ rfl) hK).form (o.comap hp) hn h
        v w := by
  rw [partForm_apply]
  obtain ⟨a, ha⟩ : ∃ a, a = relCup (c.isOpen_trace_lowFin c.part) (c.isOpen_trace_upFin c.part)
    (c.trace_both_subset c.part) h v (pairPull c.partMap (mapsTo_partMap c.mapsTo_upFin) _ w) :=
      ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨b, rfl⟩ := (bijective_toOpen (k := ℝ) c.isOpen_part c.isOpen_both
    c.compl_both_subset _).2 a
  refine (localValue_toOpen _ _ _ _ _ b).trans
    ((endFunctional_res_of_subset o hn hF (c.piece hF).isCompact c.fin_subset_both b).trans ?_)
  refine (endFunctional_comap o hn hp (c.piece hF).isCompact ?_ hK b).symm.trans (congrArg _ ha)
  exact c.compl_both_subset.trans Subtype.range_val.symm.subset

/-- **The index of an involution as a sum of local contributions**: let `T` be an orientation
preserving involution of `X`, and let the invariant part of the cut data be the union of two
disjoint invariant open sets `U` and `V`. The index of the form `(x, y) ↦ ⟨x ⌣ T^*y, [X]⟩` on
`Hᵐ(X, fin; ℝ)` is the sum of the indices of the forms of `U` and `V`. -/
theorem quadIndex_eq_add (h : (j + 1) + (j + 1) = n + 1) (hm : Even (j + 1))
    (hF : IsCompact c.finᶜ) (hT : IsOpenEmbedding c.T) (ho : o.comap hT = o)
    (hD : c.Detects ℝ (j + 1)) (hι : IsOpenEmbedding ι) (hκ : IsOpenEmbedding κ)
    (hc : range ι ∪ range κ = c.part) (hd : Disjoint (range ι) (range κ))
    (hc₁ : ∀ x, ι (T₁ x) = c.T (ι x)) (hc₂ : ∀ x, κ (T₂ x) = c.T (κ x))
    (hK₁ : IsCompact (ι ⁻¹' ((c.piece hF).low ∪ (c.piece hF).up))ᶜ)
    (hK₂ : IsCompact (κ ⁻¹' ((c.piece hF).low ∪ (c.piece hF).up))ᶜ)
    [FiniteDimensional ℝ (PairH ℝ X c.fin (j + 1))]
    [FiniteDimensional ℝ (PairH ℝ c.part (trace c.part c.lowFin) (j + 1))] :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (c.totalForm h (endFunctional o hn hF))) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap
          (((c.piece hF).comap ι T₁ hc₁ hK₁).form (k := ℝ) (o.comap hι) hn h)) +
        quadIndex (LinearMap.BilinMap.toQuadraticMap
          (((c.piece hF).comap κ T₂ hc₂ hK₂).form (k := ℝ) (o.comap hκ) hn h)) := by
  let : ChartedSpace E c.part := (⟨c.part, c.isOpen_part⟩ : Opens X).instChartedSpace
  have hp : IsOpenEmbedding (inclMap c.part) := c.isOpen_part.isOpenEmbedding_subtypeVal
  have hK : IsCompact (inclMap c.part ⁻¹' ((c.piece hF).low ∪ (c.piece hF).up))ᶜ :=
    hp.isInducing.isCompact_preimage' (c.piece hF).isCompact
      (c.compl_both_subset.trans Subtype.range_val.symm.subset)
  let P := (c.piece hF).comap (inclMap c.part) c.partMap (fun _ ↦ rfl) hK
  let ι' : C(U, c.part) := ⟨fun x ↦ ⟨ι x, hc.subset (.inl (mem_range_self x))⟩, by fun_prop⟩
  let κ' : C(V, c.part) := ⟨fun x ↦ ⟨κ x, hc.subset (.inr (mem_range_self x))⟩, by fun_prop⟩
  have hι' : IsOpenEmbedding ι' := .of_comp _ hp hι
  have hκ' : IsOpenEmbedding κ' := .of_comp _ hp hκ
  have hc' : range ι' ∪ range κ' = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨y, hy⟩ | ⟨y, hy⟩ : (x : X) ∈ range ι ∪ range κ := hc.superset x.2
    · exact .inl ⟨y, Subtype.ext hy⟩
    · exact .inr ⟨y, Subtype.ext hy⟩
  have hd' : Disjoint (range ι') (range κ') := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    exact disjoint_left.1 hd (mem_range_self y) ⟨z, congrArg Subtype.val hz⟩
  have h₀ : c.partForm h (endFunctional o hn hF) = P.form (o.comap hp) hn h :=
    LinearMap.ext₂ fun v w ↦ c.partForm_eq_form o hn h hF hp hK v w
  have : FiniteDimensional ℝ (PairH ℝ c.part P.low (j + 1)) :=
    inferInstanceAs (FiniteDimensional ℝ (PairH ℝ c.part (trace c.part c.lowFin) (j + 1)))
  have h₁ := P.quadIndex_form_add (o.comap hp) hn (T₁ := T₁) (T₂ := T₂)
    (fun x ↦ Subtype.ext (hc₁ x)) (fun x ↦ Subtype.ext (hc₂ x)) hK₁ hK₂ hι' hκ' hc' hd' h
  rw [o.comap_comap_of_comp_eq hp hι' hι rfl, o.comap_comap_of_comp_eq hp hκ' hκ rfl] at h₁
  rw [c.quadIndex_eq o hn h hm hF hT ho hD, h₀]
  exact h₁

end Cut

end TopComb.InvolutionSignature
