module

public import TopComb.Index.InvolutionDegree.Homology
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Homotopy
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Vanishing of the special Smith homology of an involution

Let `t` be an involution of a compact space `X`, let `s = 1 + t` on singular chains modulo two, and
assume that open subsets of `X` have no homology above degree `m`. Then every cycle of `s Cₘ₊₁` is
the boundary of an element of `s Cₘ₊₂` (`TopComb.InvolutionDegree.vanishes_of_dimension`), provided
that the fixed set has an open invariant neighborhood which can be deformed in `X`, by equivariant
maps, into the fixed set.

The proof is a Mayer–Vietoris argument for the complexes `s C(A)` of invariant open sets `A`
(`Van.union`). It uses barycentric subdivision, which commutes with `t`. The complement of the
neighborhood is covered by finitely many sets `W ∪ t W` with `W` open and disjoint from `t W`, for
which `s C(W ∪ t W)` is isomorphic to `C(W)` (`van_split`). This gives the vanishing two degrees
higher, and the Smith sequence passes it down to degree `m + 1`.
-/

@[expose] public section

open CategoryTheory Limits Set TauCeti Convexity
open scoped Simplicial

namespace TopComb.InvolutionDegree

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem IsCyc.add {n : ℕ} {x y : Chain X n} (hx : IsCyc n x) (hy : IsCyc n y) :
    IsCyc n (x + y) := by
  cases n with
  | zero => trivial
  | succ n => exact (map_add _ x y).trans (by rw [hx, hy, add_zero])

theorem isCyc_bd (n : ℕ) (x : Chain X (n + 1)) : IsCyc n (bd X n x) := by
  cases n with
  | zero => trivial
  | succ n => exact bd_bd n x

theorem IsCyc.push {n : ℕ} {x : Chain X n} (hx : IsCyc n x) (f : C(X, Y)) :
    IsCyc n (push f n x) := by
  cases n with
  | zero => trivial
  | succ n => exact (bd_push f n x).trans (by rw [hx, map_zero])

/-! ### Barycentric subdivision -/

section Subdivision

/-- The coefficient module. -/
abbrev coeffTwo : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

variable (X) in
/-- Barycentric subdivision of chains. -/
abbrev sd (n : ℕ) : Chain X n →ₗ[ZMod 2] Chain X n :=
  (singularSubdivisionX coeffTwo (TopCat.of X) n).hom

variable (X) in
/-- The chain homotopy from the identity to barycentric subdivision. -/
abbrev sdPrism (n : ℕ) : Chain X n →ₗ[ZMod 2] Chain X (n + 1) :=
  (singularPrismX coeffTwo (TopCat.of X) n).hom

theorem sd_zero (c : Chain X 0) : sd X 0 c = c :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (singularSubdivisionX_zero (R := coeffTwo) (X := TopCat.of X))) c :)

theorem sdPrism_bd (n : ℕ) (c : Chain X (n + 1)) :
    sdPrism X n (bd X n c) + bd X (n + 1) (sdPrism X (n + 1) c) = c + sd X (n + 1) c := by
  have h : sdPrism X n (bd X n c) + bd X (n + 1) (sdPrism X (n + 1) c) = c - sd X (n + 1) c :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (singularPrismX_boundary_add_boundary_singularPrismX coeffTwo (TopCat.of X) n)) c :)
  rw [h, sub_eq_iff_eq_add, add_assoc, SmithComplex.add_self, add_zero]

theorem sdPrism_push (f : C(X, Y)) (n : ℕ) (c : Chain X n) :
    sdPrism Y n (push f n c) = push f (n + 1) (sdPrism X n c) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (singularPrismX_naturality coeffTwo (TopCat.of X) (TopCat.ofHom f) n)) c :)

theorem sd_push (f : C(X, Y)) (n : ℕ) (c : Chain X n) :
    sd Y n (push f n c) = push f n (sd X n c) := by
  have h : ((singularChains (ZMod 2)).map (TopCat.ofHom f)).f n ≫
        singularSubdivisionX coeffTwo (TopCat.of Y) n =
      singularSubdivisionX coeffTwo (TopCat.of X) n ≫
        ((singularChains (ZMod 2)).map (TopCat.ofHom f)).f n := by
    rw [← singularSubdivisionChainMap_f, ← singularSubdivisionChainMap_f,
      ← singularSubdivision_app, ← singularSubdivision_app]
    exact congrArg (fun φ => φ.f n) ((singularSubdivision coeffTwo).naturality (TopCat.ofHom f))
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) c :)

theorem sd_iterate_push (f : C(X, Y)) (n N : ℕ) (c : Chain X n) :
    (sd Y n)^[N] (push f n c) = push f n ((sd X n)^[N] c) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', ih, sd_push, Function.iterate_succ_apply']

theorem sd_iterate_singularChain {k n : ℕ} (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) (N : ℕ)
    (c : (Fin (n + 1) → StdSimplex ℝ (Fin (k + 1))) →₀ ℤ) (a : ZMod 2) :
    (sd X n)^[N] ((AffineChain.singularChain (X := TopCat.of X) coeffTwo σ n c).hom a) =
      (AffineChain.singularChain (X := TopCat.of X) coeffTwo σ n
        ((AffineChain.subdivision _ n)^[N] c)).hom a := by
  induction N with
  | zero => rfl
  | succ N ih =>
    refine (Function.iterate_succ_apply' _ _ _).trans ((congrArg (sd X n) ih).trans ?_)
    rw [Function.iterate_succ_apply', AffineChain.singularChain_subdivision]
    rfl

/-- An affine chain whose simplices are carried into members of a family by a singular simplex is
pushed forward to a chain in the sum of the chains of the members. -/
theorem singularChain_mem {k n : ℕ} (σ : C(StdSimplex ℝ (Fin (k + 1)), X))
    (c : (Fin (n + 1) → StdSimplex ℝ (Fin (k + 1))) →₀ ℤ) (a : ZMod 2)
    (P : Submodule (ZMod 2) (Chain X n)) {S : Set (Set X)} (hS : ∀ A ∈ S, supp A n ≤ P)
    (hc : ∀ v ∈ c.support, ∃ A ∈ S, range (σ.comp (StdSimplex.continuousAffineMapMk v)) ⊆ A) :
    (AffineChain.singularChain (X := TopCat.of X) coeffTwo σ n c).hom a ∈ P := by
  rw [← c.sum_single, map_finsuppSum, Finsupp.sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine sum_mem fun v hv => ?_
  rw [AffineChain.singularChain_single, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  refine zsmul_mem ?_ _
  obtain ⟨A, hA, h⟩ := hc v hv
  refine hS A hA (mem_supp_iff.2 fun τ hτ => ?_)
  set τ' : Simp X n := ((TopCat.of X).toSSetObjEquiv _).symm
    (σ.comp (StdSimplex.continuousAffineMapMk v))
  have h1 : coeff X n (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := coeffTwo) τ').hom a)
      = Finsupp.single τ' a := SSet.chainsLinearEquivFinsupp_ιChainComplex _ _ _
  refine (DFunLike.congr_fun h1 τ).trans (Finsupp.single_eq_of_ne ?_)
  rintro rfl
  refine hτ ?_
  rwa [show τ'.map = σ.comp (StdSimplex.continuousAffineMapMk v) from
    Equiv.apply_symm_apply _ _]

/-- Iterated subdivision makes chains small for a cover by two open sets. -/
theorem exists_sd_iterate_mem {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {n : ℕ} (c : Chain X n) : ∃ N₀, ∀ N ≥ N₀, (sd X n)^[N] c ∈ supp U n ⊔ supp V n := by
  obtain ⟨f, rfl⟩ := (coeff X n).symm.surjective c
  have hadd : ∀ N (x y : Chain X n), (sd X n)^[N] (x + y) = (sd X n)^[N] x + (sd X n)^[N] y :=
    fun N x y => iterate_map_add _ _ _ _
  induction f using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, fun N _ => ?_⟩
    rw [map_zero, iterate_map_zero]
    exact zero_mem _
  | add f g hf hg =>
    obtain ⟨N₁, h1⟩ := hf
    obtain ⟨N₂, h2⟩ := hg
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    rw [map_add, hadd]
    exact add_mem (h1 N ((le_max_left _ _).trans hN)) (h2 N ((le_max_right _ _).trans hN))
  | single σ a =>
    obtain ⟨N₀, h⟩ := ContinuousMap.exists_forall_mem_support_subdivision_iterate_range_subset
      σ.map (U := fun b : Bool => bif b then U else V) (by rintro (_ | _) <;> assumption)
      (by rw [← union_eq_iUnion, hUV]) n
    refine ⟨N₀, fun N hN => ?_⟩
    have h1 : (coeff X n).symm (Finsupp.single σ a) =
        (AffineChain.singularChain (X := TopCat.of X) coeffTwo σ.map n
          (AffineChain.simplex n)).hom a := by
      rw [AffineChain.singularChain_simplex]
      exact SSet.chainsLinearEquivFinsupp_symm_single _ _ _
    rw [h1, sd_iterate_singularChain]
    refine singularChain_mem σ.map _ a _ (S := {U, V}) ?_ fun v hv => ?_
    · rintro A (rfl | rfl)
      exacts [le_sup_left, le_sup_right]
    · obtain ⟨_ | _, hb⟩ := h N hN _ v hv
      exacts [⟨V, .inr rfl, hb⟩, ⟨U, .inl rfl, hb⟩]

end Subdivision

/-! ### Mayer–Vietoris for invariant open sets -/

section Involution

variable {t : C(X, X)} (ht : ∀ x, t (t x) = x)

variable (t) in
/-- Every cycle of `s C(A)` in degree `n` is the boundary of an element of `s C(D)`. -/
def Van (A D : Set X) (n : ℕ) : Prop :=
  ∀ a ∈ supp A n, IsCyc n (sig t n a) → ∃ b ∈ supp D (n + 1), sig t n a = bd X n (sig t (n + 1) b)

theorem bd_sig (n : ℕ) (c : Chain X (n + 1)) : bd X n (sig t (n + 1) c) = sig t n (bd X n c) := by
  rw [sig_apply, sig_apply, map_add, bd_push]

theorem vanishes_iff {n : ℕ} : (smith t ht).Vanishes n ↔ Van t univ univ n := by
  constructor
  · intro h a _ ha
    obtain ⟨b, hb⟩ := h a ((smith_isCycle_iff ht).2 ha)
    exact ⟨b, mem_supp_univ _, hb⟩
  · intro h a ha
    obtain ⟨b, -, hb⟩ := h a (mem_supp_univ _) ((smith_isCycle_iff ht).1 ha)
    exact ⟨b, hb⟩

theorem sd_mem_supp {A : Set X} {n : ℕ} {c : Chain X n} (hc : c ∈ supp A n) :
    sd X n c ∈ supp A n := by
  obtain ⟨c', rfl⟩ := mem_supp_iff_exists.1 hc
  rw [sd_push]
  exact mem_supp_iff_exists.2 ⟨_, rfl⟩

theorem sdPrism_mem_supp {A : Set X} {n : ℕ} {c : Chain X n} (hc : c ∈ supp A n) :
    sdPrism X n c ∈ supp A (n + 1) := by
  obtain ⟨c', rfl⟩ := mem_supp_iff_exists.1 hc
  rw [sdPrism_push]
  exact mem_supp_iff_exists.2 ⟨_, rfl⟩

/-- Subdivision does not change the class of a cycle of `s C(A)`. -/
theorem exists_sig_eq_sig_sd {A : Set X} {n : ℕ} {a : Chain X n} (ha : a ∈ supp A n)
    (hc : IsCyc n (sig t n a)) :
    ∃ b ∈ supp A (n + 1), sig t n a = sig t n (sd X n a) + bd X n (sig t (n + 1) b) := by
  cases n with
  | zero => exact ⟨0, zero_mem _, by rw [sd_zero, map_zero, map_zero, add_zero]⟩
  | succ n =>
    refine ⟨sdPrism X (n + 1) a, sdPrism_mem_supp ha, ?_⟩
    have h1 : sig t (n + 1) (sdPrism X n (bd X n a)) = 0 := by
      rw [sig_apply, ← sdPrism_push, ← map_add, ← sig_apply, ← bd_sig]
      exact (congrArg _ hc).trans (map_zero _)
    have h2 := congrArg (sig t (n + 1)) (sdPrism_bd n a)
    rw [map_add, map_add, h1, zero_add] at h2
    rw [bd_sig, h2, add_comm (sig t (n + 1) a), ← add_assoc, SmithComplex.add_self, zero_add]

theorem exists_sig_eq_sig_sd_iterate {A : Set X} {n : ℕ} {a : Chain X n} (ha : a ∈ supp A n)
    (hc : IsCyc n (sig t n a)) (N : ℕ) :
    (sd X n)^[N] a ∈ supp A n ∧ ∃ b ∈ supp A (n + 1),
      sig t n a = sig t n ((sd X n)^[N] a) + bd X n (sig t (n + 1) b) := by
  induction N with
  | zero => exact ⟨ha, 0, zero_mem _, by rw [map_zero, map_zero, add_zero]; rfl⟩
  | succ N ih =>
    obtain ⟨h1, b, hb, h2⟩ := ih
    have h3 : IsCyc n (sig t n ((sd X n)^[N] a)) := by
      have h4 : sig t n ((sd X n)^[N] a) = sig t n a + bd X n (sig t (n + 1) b) := by
        rw [h2, add_assoc, SmithComplex.add_self, add_zero]
      rw [h4]
      exact hc.add (isCyc_bd n _)
    obtain ⟨b', hb', h5⟩ := exists_sig_eq_sig_sd h1 h3
    rw [Function.iterate_succ_apply']
    refine ⟨sd_mem_supp h1, b' + b, add_mem hb' hb, ?_⟩
    rw [h2, h5, map_add, map_add, add_assoc]

/-- A cycle of `s C(U ∪ V)` is homologous to one that comes from chains in `U` and in `V`. -/
theorem exists_small_rep {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {n : ℕ} {a : Chain X n}
    (ha : a ∈ supp (U ∪ V) n) (hc : IsCyc n (sig t n a)) :
    ∃ a₀ ∈ supp U n, ∃ a₁ ∈ supp V n, ∃ b ∈ supp (U ∪ V) (n + 1),
      sig t n a = sig t n (a₀ + a₁) + bd X n (sig t (n + 1) b) := by
  obtain ⟨c, hc'⟩ := mem_supp_iff_exists.1 ha
  obtain ⟨N, hN⟩ := exists_sd_iterate_mem (hU.preimage (incl (U ∪ V)).continuous)
    (hV.preimage (incl (U ∪ V)).continuous) (eq_univ_of_forall fun x => x.2) c
  obtain ⟨c₀, h0, c₁, h1, h2⟩ := Submodule.mem_sup.1 (hN N le_rfl)
  obtain ⟨-, b, hb, h3⟩ := exists_sig_eq_sig_sd_iterate ha hc N
  refine ⟨push (incl (U ∪ V)) n c₀, push_mem_supp (fun _ h => h) h0, push (incl (U ∪ V)) n c₁,
    push_mem_supp (fun _ h => h) h1, b, hb, ?_⟩
  rw [h3, ← map_add, h2, ← hc', sd_iterate_push]

include ht in
/-- **Mayer–Vietoris** for the complexes `s C(A)` of invariant open sets. -/
theorem Van.union {U V D : Set X} (hU : IsOpen U) (hV : IsOpen V) (htU : MapsTo t U U)
    (htV : MapsTo t V V) (hD : U ∪ V ⊆ D) {n : ℕ} (h0 : Van t U D (n + 1))
    (h1 : Van t V D (n + 1)) (h2 : Van t (U ∩ V) (U ∩ V) n) : Van t (U ∪ V) D (n + 1) := by
  intro a ha hc
  obtain ⟨a₀, ha0, a₁, ha1, b, hb, hab⟩ := exists_small_rep hU hV ha hc
  have h3 : sig t n (bd X n a₀) = sig t n (bd X n a₁) := by
    refine SmithComplex.eq_of_add_eq_zero ?_
    have h4 : bd X n (sig t (n + 1) (a₀ + a₁)) = 0 := by
      have h5 := congrArg (bd X n) hab
      rw [map_add, bd_bd, add_zero] at h5
      exact h5.symm.trans hc
    rwa [bd_sig, map_add, map_add] at h4
  have hinv : MapsTo t (U ∩ V) (U ∩ V) := fun x hx => ⟨htU hx.1, htV hx.2⟩
  have h4 : sig t n (cut (U ∩ V) n (bd X n a₀)) = sig t n (bd X n a₀) := by
    rw [← cut_sig t ht hinv]
    refine cut_eq_self (mem_supp_inter (sig_mem_supp t htU (bd_mem_supp ha0)) ?_)
    rw [h3]
    exact sig_mem_supp t htV (bd_mem_supp ha1)
  obtain ⟨c, hcm, hc'⟩ := h2 _ (cut_mem_supp _ (bd X n a₀)) (by
    rw [h4, ← bd_sig]
    exact isCyc_bd n _)
  rw [h4] at hc'
  obtain ⟨b₀, hb0, h5⟩ := h0 (a₀ + c) (add_mem ha0 (supp_mono inter_subset_left _ hcm)) (by
    change bd X n _ = 0
    rw [map_add, map_add, ← hc', bd_sig, SmithComplex.add_self])
  obtain ⟨b₁, hb1, h6⟩ := h1 (a₁ + c) (add_mem ha1 (supp_mono inter_subset_right _ hcm)) (by
    change bd X n _ = 0
    rw [map_add, map_add, ← hc', bd_sig, h3, SmithComplex.add_self])
  refine ⟨b₀ + b₁ + b, add_mem (add_mem hb0 hb1) (supp_mono hD _ hb), ?_⟩
  rw [hab, map_add (sig t (n + 1 + 1)), map_add (bd X (n + 1)), map_add (sig t (n + 1 + 1)),
    map_add (bd X (n + 1)), ← h5, ← h6, map_add, map_add, map_add, add_add_add_comm,
    SmithComplex.add_self, add_zero]

/-! ### Sets on which the involution interchanges two parts -/

theorem sig_push_self (hinv : ∀ x, t (t x) = x) (n : ℕ) (c : Chain X n) :
    sig t n (push t n c) = sig t n c := by
  rw [sig_apply, sig_apply, push_push_self t hinv, add_comm]

/-- A chain in the union of two disjoint open sets is the sum of its two parts. -/
theorem cut_add_cut {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) {n : ℕ}
    {c : Chain X n} (hc : c ∈ supp (A ∪ B) n) : cut A n c + cut B n c = c := by
  classical
  apply (coeff X n).injective
  ext σ
  rw [map_add, Finsupp.add_apply, coeff_cut, coeff_cut]
  have hne : (range σ.map).Nonempty := range_nonempty _
  by_cases h : range σ.map ⊆ A ∪ B
  · rcases (isPreconnected_range σ.map.continuous).subset_or_subset hA hB hAB h with h1 | h1
    · have h2 : ¬ range σ.map ⊆ B := fun h2 => by
        obtain ⟨x, hx⟩ := hne
        exact hAB.notMem_of_mem_left (h1 hx) (h2 hx)
      simp [h1, h2]
    · have h2 : ¬ range σ.map ⊆ A := fun h2 => by
        obtain ⟨x, hx⟩ := hne
        exact hAB.notMem_of_mem_left (h2 hx) (h1 hx)
      simp [h1, h2]
  · rw [mem_supp_iff.1 hc σ h, ite_eq_right fun h1 => h (h1.trans subset_union_left),
      ite_eq_right fun h1 => h (h1.trans subset_union_right), add_zero]

include ht in
/-- If the open set `W` is disjoint from its translate, then `s C(W ∪ t W)` is isomorphic to `C(W)`,
and vanishes in the degrees in which `W` has no homology. -/
theorem van_split {W : Set X} (hW : IsOpen W) (hd : Disjoint W (t ⁻¹' W)) {n : ℕ}
    (hH : IsZero (H W n)) : Van t (W ∪ t ⁻¹' W) (W ∪ t ⁻¹' W) n := by
  intro a ha hc
  set a' := cut W n a + push t n (cut (t ⁻¹' W) n a) with ha'
  have h1 : sig t n a = sig t n a' := by
    rw [ha', map_add, sig_push_self ht, ← map_add,
      cut_add_cut hW (hW.preimage t.continuous) hd ha]
  have h2 : a' ∈ supp W n := add_mem (cut_mem_supp _ _)
    (push_mem_supp (A := t ⁻¹' W) (fun _ h => h) (cut_mem_supp _ _))
  have h3 : IsCyc n a' := by
    cases n with
    | zero => trivial
    | succ n =>
      have h4 : sig t n (bd X n a') = 0 := by
        rw [← bd_sig, ← h1]
        exact hc
      have h5 : bd X n a' = push t n (bd X n a') := SmithComplex.eq_of_add_eq_zero h4
      have h6 : bd X n a' ∈ supp (t ⁻¹' W) n := by
        rw [h5]
        refine push_mem_supp (A := W) (fun x hx => ?_) (bd_mem_supp h2)
        rwa [mem_preimage, ht]
      have h7 := mem_supp_inter (bd_mem_supp h2) h6
      rw [hd.inter_eq] at h7
      exact eq_zero_of_mem_supp_empty h7
  obtain ⟨c, hc'⟩ := mem_supp_iff_exists.1 h2
  obtain ⟨z, rfl⟩ := exists_eq_bd hH (isCyc_of_push_incl (hc'.symm ▸ h3))
  refine ⟨push (incl W) (n + 1) z, supp_mono subset_union_left _
    (mem_supp_iff_exists.2 ⟨z, rfl⟩), ?_⟩
  rw [h1, ← hc', ← bd_push, bd_sig]

include ht in
theorem mapsTo_split (W : Set X) : MapsTo t (W ∪ t ⁻¹' W) (W ∪ t ⁻¹' W) := by
  rintro x (hx | hx)
  · exact .inr (by rwa [mem_preimage, ht])
  · exact .inl hx

include ht in
/-- The vanishing for a finite union of sets `W ∪ t W` with `W` disjoint from `t W`. -/
theorem van_biUnion {ι : Type*} (s : Finset ι) {m : ℕ}
    (hH : ∀ O : Set X, IsOpen O → ∀ k, m < k → IsZero (H O k)) {n : ℕ} (hn : m < n) :
    ∀ W : ι → Set X, (∀ i, IsOpen (W i)) → (∀ i, Disjoint (W i) (t ⁻¹' W i)) →
      Van t (⋃ i ∈ s, (W i ∪ t ⁻¹' W i)) (⋃ i ∈ s, (W i ∪ t ⁻¹' W i)) (n + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro W _ _ a ha _
    have h1 : a = 0 := eq_zero_of_mem_supp_empty (by simpa using ha)
    exact ⟨0, zero_mem _, by rw [h1, map_zero, map_zero, map_zero]⟩
  | insert i s his ih =>
    intro W hW hd
    rw [Finset.set_biUnion_insert]
    set B := ⋃ j ∈ s, (W j ∪ t ⁻¹' W j) with hB
    have hBo : IsOpen B := isOpen_biUnion fun j _ => (hW j).union ((hW j).preimage t.continuous)
    have hBt : MapsTo t B B := by
      intro x hx
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨j, hj, mapsTo_split ht (W j) hx⟩
    have hBt' : t ⁻¹' B = B := Subset.antisymm (fun x hx => by
      have := hBt hx
      rwa [ht] at this) hBt
    have h1 : (W i ∪ t ⁻¹' W i) ∩ B = (W i ∩ B) ∪ t ⁻¹' (W i ∩ B) := by
      rw [preimage_inter, hBt', union_inter_distrib_right]
    refine Van.union ht ((hW i).union ((hW i).preimage t.continuous)) hBo (mapsTo_split ht _) hBt
      subset_rfl ?_ ?_ ?_
    · intro a ha hc
      obtain ⟨b, hb, h⟩ := van_split ht (hW i) (hd i) (hH _ (hW i) _ (hn.trans n.lt_succ_self))
        a ha hc
      exact ⟨b, supp_mono subset_union_left _ hb, h⟩
    · intro a ha hc
      obtain ⟨b, hb, h⟩ := ih W hW hd a ha hc
      exact ⟨b, supp_mono subset_union_right _ hb, h⟩
    · rw [h1]
      exact van_split ht ((hW i).inter hBo) ((hd i).mono inter_subset_left
        (preimage_mono inter_subset_left)) (hH _ ((hW i).inter hBo) _ hn)

/-! ### Deformations into the fixed set -/

/-- The chain homotopy of a homotopy, natural for commuting maps. -/
theorem exists_chainHomotopy {f g : C(X, Y)} (F : f.Homotopy g) :
    ∃ P : ∀ n, Chain X n →ₗ[ZMod 2] Chain Y (n + 1),
      (∀ n c, IsCyc n c → push f n c = bd Y n (P n c) + push g n c) ∧
      ∀ (u : C(X, X)) (v : C(Y, Y)), (∀ s x, F (s, u x) = v (F (s, x))) →
        ∀ n c, P n (push u n c) = push v (n + 1) (P n c) := by
  let F' : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := F
  let K := F'.toSSet.chainComplexMap coeffTwo
  refine ⟨fun n => (K.hom n (n + 1)).hom, fun n c hc => ?_, fun u v h n c => ?_⟩
  · have h1 := (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.comm n)) c :)
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex] at h1
      exact h1
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h1
      have h2 : (K.hom n (n + 1)).hom (bd X n c) = 0 :=
        (congrArg (K.hom n (n + 1)).hom (hc : bd X n c = 0)).trans (map_zero _)
      refine h1.trans ?_
      change (K.hom n (n + 1)).hom (bd X n c) + _ + _ = _
      rw [h2, zero_add]
      rfl
  · have h1 := SSet.Homotopy.chainComplexMap_hom_comm (u := TopCat.toSSet.map (TopCat.ofHom u))
      (v := TopCat.toSSet.map (TopCat.ofHom v)) F'.toSSet F'.toSSet (by
        have h2 : MonoidalCategory.whiskerRight (TopCat.ofHom u) TopCat.I ≫ F'.h =
            F'.h ≫ TopCat.ofHom v := by
          ext p
          exact h _ _
        simp only [TopCat.Homotopy.toSSet, Category.assoc,
          ← MonoidalCategory.whisker_exchange_assoc, ← Functor.map_comp, ← h2]
        simp) coeffTwo n (n + 1)
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) c :)

/-- If the invariant set `U` can be deformed in `X`, by equivariant maps, into the fixed set, then
every cycle of `s C(U)` bounds in `s C(X)`. -/
theorem van_of_homotopy {U : Set X} (htU : MapsTo t U U) {g : C(U, X)}
    (F : (incl U).Homotopy g) (hF : ∀ s (x : U), F (s, ⟨t x, htU x.2⟩) = t (F (s, x)))
    (hg : ∀ x, t (g x) = g x) (n : ℕ) : Van t U univ n := by
  intro a ha hc
  obtain ⟨c, rfl⟩ := mem_supp_iff_exists.1 ha
  obtain ⟨P, h1, h2⟩ := exists_chainHomotopy F
  let u : C(U, U) := ⟨fun x => ⟨t x, htU x.2⟩,
    (t.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h3 := h2 u t hF
  have h4 : push (incl U) n (sig u n c) = sig t n (push (incl U) n c) :=
    sig_push (t := u) (t' := t) (f := incl U) (fun _ => rfl) n c
  have h5 : IsCyc n (sig u n c) := isCyc_of_push_incl (h4.symm ▸ hc)
  refine ⟨P n c, mem_supp_univ _, ?_⟩
  have h6 : sig t (n + 1) (P n c) = P n (sig u n c) := by
    rw [sig_apply, sig_apply, map_add, h3]
  have h7 : push g n (sig u n c) = 0 := by
    have h8 : push g n (push u n c) = push g n c := by
      rw [push_push]
      congr 1
      have : g.comp u = g := by
        ext x
        have h9 := hF 1 x
        rw [F.apply_one, F.apply_one, hg] at h9
        exact h9
      rw [this]
    rw [sig_apply, map_add, h8, SmithComplex.add_self]
  rw [← h4, h1 n _ h5, h6, h7, add_zero]

include ht in
/-- **Vanishing of the special Smith homology above the dimension.** Let `X` be a compact Hausdorff
space whose open subsets have no homology modulo two above degree `m`, and let an open invariant
neighborhood `U` of the fixed set of the involution `t` be deformable in `X`, by equivariant maps,
into the fixed set. Then the complex `s C(X)` has no homology in degree `m + 1`. -/
theorem vanishes_of_dimension [CompactSpace X] [T2Space X] {m : ℕ}
    (hH : ∀ O : Set X, IsOpen O → ∀ k, m < k → IsZero (H O k)) {U : Set X} (hU : IsOpen U)
    (hfix : Fix t ⊆ U) (htU : MapsTo t U U) (hv : ∀ n, Van t U univ n) :
    (smith t ht).Vanishes (m + 1) := by
  classical
  -- the free part is covered by finitely many sets `W ∪ t W`
  have h1 : ∀ x : X, ∃ W : Set X, IsOpen W ∧ Disjoint W (t ⁻¹' W) ∧ (x ∉ U → x ∈ W) := by
    intro x
    by_cases hx : x ∈ U
    · exact ⟨∅, isOpen_empty, disjoint_bot_left, fun h => (h hx).elim⟩
    · obtain ⟨O₁, O₂, h1, h2, hx1, hx2, h3⟩ := t2_separation fun h : x = t x => hx (hfix h.symm)
      refine ⟨O₁ ∩ t ⁻¹' O₂, h1.inter (h2.preimage t.continuous), ?_, fun _ => ⟨hx1, hx2⟩⟩
      exact Set.disjoint_left.2 fun y hy hy' => h3.notMem_of_mem_left hy'.1 hy.2
  choose W hWo hWd hWx using h1
  obtain ⟨s, hs⟩ := hU.isClosed_compl.isCompact.elim_finite_subcover W hWo
    fun x hx => mem_iUnion.2 ⟨x, hWx x hx⟩
  set B := ⋃ i ∈ s, (W i ∪ t ⁻¹' W i) with hB
  have hBo : IsOpen B := isOpen_biUnion fun j _ => (hWo j).union ((hWo j).preimage t.continuous)
  have hBt : MapsTo t B B := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨j, hj, mapsTo_split ht (W j) hx⟩
  have hUB : U ∪ B = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ U
    · exact .inl hx
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs hx)
      exact .inr (mem_iUnion₂.2 ⟨i, hi, .inl hxi⟩)
  have hUt : t ⁻¹' U = U := Subset.antisymm (fun x hx => by
    have := htU hx
    rwa [ht] at this) htU
  have h2 : U ∩ B = ⋃ i ∈ s, ((W i ∩ U) ∪ t ⁻¹' (W i ∩ U)) := by
    rw [hB, inter_iUnion₂]
    refine iUnion₂_congr fun i _ => ?_
    rw [preimage_inter, hUt, inter_comm, union_inter_distrib_right]
  have h3 : Van t (U ∪ B) univ (m + 1 + 1 + 1) := by
    refine Van.union ht hU hBo htU hBt (subset_univ _) (hv _) ?_ ?_
    · intro a ha hc
      obtain ⟨b, -, h⟩ := van_biUnion ht s hH (n := m + 1 + 1) (by omega) W hWo hWd a ha hc
      exact ⟨b, mem_supp_univ _, h⟩
    · rw [h2]
      exact van_biUnion ht s hH (n := m + 1) (by omega) _ (fun i => (hWo i).inter hU)
        fun i => (hWd i).mono inter_subset_left (preimage_mono inter_subset_left)
  rw [hUB] at h3
  -- the Smith sequence passes the vanishing down
  have h4 : ∀ k, m < k → ∀ x, (smith t ht).IsCycle k x → ∃ y, x = (smith t ht).d k y := by
    intro k hk x hx
    obtain ⟨c, rfl⟩ := mem_supp_iff_exists.1 (mem_supp_univ x)
    obtain ⟨z, rfl⟩ := exists_eq_bd (hH univ isOpen_univ k hk)
      (isCyc_of_push_incl ((smith_isCycle_iff ht).1 hx))
    exact ⟨push (incl univ) (k + 1) z, (bd_push _ _ _).symm⟩
  exact (((vanishes_iff ht).2 h3).of_succ (h4 _ (by omega))).of_succ (h4 _ (by omega))

end Involution

end

end TopComb.InvolutionDegree
