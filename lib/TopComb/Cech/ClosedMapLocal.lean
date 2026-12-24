module

public import TopComb.Cech.ClosedUnionSequence
public import TopComb.Cech.FinitisticCover
public import TopComb.Cech.OpenUnionGluing
public import TopComb.Cech.SemifreeThom

/-!
# Maps that induce isomorphisms locally on a finitistic space

Let `q : Y → B` be a continuous map of paracompact Hausdorff spaces, `K ⊆ B` closed, `M` a
coefficient module and `N` a natural number. A subset `C ⊆ B` is called *good* here
(`Cech.IsBijectiveOver`) if `q⁻¹(C) → C` induces bijections
`Ȟⁿ(C, K ∩ C; M) → Ȟⁿ(q⁻¹(C), q⁻¹(K ∩ C); M)` for all `n < N`. If `C` is closed and finitistic and
every point of `C` has a neighbourhood `W` such that all closed `D ⊆ W ∩ C` are good, then `C` is
good (`Cech.isBijectiveOver_of_local`).

**Proof.** A union of a disjoint family of relatively open good sets is good, since Čech cohomology
is additive (`Cech.eq_zero_of_forall_restrict_open`, `Cech.exists_forall_restrict_open_eq`). Hence
Ostrand's construction (`Cech.Finitistic.exists_closed_cover`) covers `C` by finitely many closed
sets all of whose closed subsets are good, and the Mayer–Vietoris sequences and the five lemma
apply. For a proper map with acyclic fibres this is the pattern of the theorem of Vietoris and Begle
on finitistic spaces.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology

universe u v

namespace TopComb.Cech

section Homeomorph

variable {Y₁ Y₂ B₁ B₂ : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace B₁]
  [TopologicalSpace B₂] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Homeomorphic maps**: if `f₂ ∘ e' = e ∘ f₁` for homeomorphisms `e'`, `e` and `f₂` induces a
bijection `Ȟⁿ(B₂, K; M) → Ȟⁿ(Y₂, f₂⁻¹(K); M)`, then `f₁` induces a bijection
`Ȟⁿ(B₁, e⁻¹(K); M) → Ȟⁿ(Y₁, f₁⁻¹e⁻¹(K); M)`. -/
theorem bijective_cohomologyMap_of_homeomorph (e' : Y₁ ≃ₜ Y₂) (e : B₁ ≃ₜ B₂) {f₁ : Y₁ → B₁}
    {f₂ : Y₂ → B₂} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (h : ∀ y, f₂ (e' y) = e (f₁ y))
    {K₁ : Set B₁} {K₂ : Set B₂} (hK : e ⁻¹' K₂ = K₁)
    (H : Function.Bijective (cohomologyMap .rel M n hf₂ (punit_equivariant f₂)
      (subset_rfl : f₂ ⁻¹' K₂ ⊆ _)).hom) :
    Function.Bijective (cohomologyMap .rel M n hf₁ (punit_equivariant f₁)
      (subset_rfl : f₁ ⁻¹' K₁ ⊆ _)).hom := by
  have hK' : e' ⁻¹' (f₂ ⁻¹' K₂) = f₁ ⁻¹' K₁ := by
    ext y
    rw [mem_preimage, mem_preimage, h, mem_preimage, ← hK, mem_preimage]
  have h₁ := bijective_cohomologyMap_of_comp M n e'.continuous hf₂ (hf₂.comp e'.continuous)
    (fun _ => rfl) hK'.ge subset_rfl hK'.ge (bijective_cohomologyMap_homeomorph M n e' hK') H
  refine (Function.Bijective.of_comp_iff _ (bijective_cohomologyMap_homeomorph M n e hK)).1 ?_
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr h₁
  exact cohomologyMap_apply_comp hf₁ e.continuous (hf₂.comp e'.continuous) (fun y => (h y).symm)
    hK.ge subset_rfl hK'.ge x

end Homeomorph

/-- The subset `U` of the subspace `D` as a subspace of the space. -/
def imageValHomeomorph {B : Type*} [TopologicalSpace B] {D : Set B} (U : Set D) :
    U ≃ₜ ↥(Subtype.val '' U : Set B) where
  toFun x := ⟨x.1.1, x.1, x.2, rfl⟩
  invFun x := ⟨⟨x.1, by obtain ⟨y, -, h⟩ := x.2; exact h ▸ y.2⟩, by
    obtain ⟨y, hy, h⟩ := x.2
    exact (Subtype.ext h : y = ⟨x.1, _⟩) ▸ hy⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section DisjointOpen

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {S : Type*} {U : S → Set Z}
  (hU : ∀ s, IsOpen (U s)) (hcov : ⋃ s, U s = univ)
  (hd : Pairwise fun s t => Disjoint (U s) (U t)) {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {n : ℕ} {Q : Set Z}

include hU hcov hd in
/-- **Maps to disjoint unions of open sets**: let `Z` be the union of pairwise disjoint open sets
`U s`. If the restrictions `f⁻¹(U s) → U s` of `f : Y → Z` induce bijections
`Ȟⁿ(U s, Q ∩ U s; M) → Ȟⁿ(f⁻¹(U s), f⁻¹(Q) ∩ f⁻¹(U s); M)`, then `f` induces a bijection
`Ȟⁿ(Z, Q; M) → Ȟⁿ(Y, f⁻¹(Q); M)`. -/
theorem bijective_cohomologyMap_of_disjoint_open {f : Y → Z}
    (hf : Continuous f) (H : ∀ s, Function.Bijective (cohomologyMap .rel M n
      (hf.restrictPreimage (s := U s)) (punit_equivariant _)
      (subset_rfl : (U s).restrictPreimage f ⁻¹' (Subtype.val ⁻¹' Q) ⊆ _)).hom) :
    Function.Bijective (cohomologyMap .rel M n hf (punit_equivariant f)
      (subset_rfl : f ⁻¹' Q ⊆ _)).hom := by
  have hcov' : ⋃ s, f ⁻¹' U s = univ := by rw [← preimage_iUnion, hcov, preimage_univ]
  have hd' : Pairwise fun s t => Disjoint (f ⁻¹' U s) (f ⁻¹' U t) := fun s t h =>
    (hd h).preimage f
  have sq : ∀ s x, (cohomologyMap .rel M n (hf.restrictPreimage (s := U s)) (punit_equivariant _)
      (subset_rfl : (U s).restrictPreimage f ⁻¹' (Subtype.val ⁻¹' Q) ⊆ _)).hom
        ((cohomologyMap .rel M n (continuous_subtype_val : Continuous (Subtype.val : U s → Z))
          (punit_equivariant _) (subset_refl (Subtype.val ⁻¹' Q))).hom x) =
      (cohomologyMap .rel M n (continuous_subtype_val :
        Continuous (Subtype.val : ↥(f ⁻¹' U s) → Y)) (punit_equivariant _)
          (subset_refl (Subtype.val ⁻¹' (f ⁻¹' Q)))).hom
        ((cohomologyMap .rel M n hf (punit_equivariant f)
          (subset_rfl : f ⁻¹' Q ⊆ _)).hom x) := fun s x =>
    cohomologyMap_apply_eq_apply (hf.restrictPreimage (s := U s)) continuous_subtype_val
      continuous_subtype_val hf (fun _ => rfl) (subset_refl _) (subset_refl _) (subset_refl _)
      (subset_refl _) x
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx =>
      eq_zero_of_forall_restrict_open hU hcov hd x fun s => (H s).1 ?_
    exact (sq s x).trans ((congrArg _ hx).trans ((map_zero _).trans (map_zero _).symm))
  · intro y
    choose x hx using fun s => (H s).2 ((cohomologyMap .rel M n (continuous_subtype_val :
        Continuous (Subtype.val : ↥(f ⁻¹' U s) → Y)) (punit_equivariant _)
          (subset_refl (Subtype.val ⁻¹' (f ⁻¹' Q)))).hom y)
    obtain ⟨z, hz⟩ := exists_forall_restrict_open_eq hU hcov hd x
    refine ⟨z, sub_eq_zero.1 (eq_zero_of_forall_restrict_open (fun s => (hU s).preimage hf) hcov'
      hd' _ fun s => ?_)⟩
    exact (map_sub _ _ _).trans (sub_eq_zero.2
      ((sq s z).symm.trans ((congrArg _ (hz s)).trans (hx s))))

end DisjointOpen

variable {Y B : Type u} [TopologicalSpace Y] [TopologicalSpace B] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {q : Y → B} (hq : Continuous q) (K : Set B)

/-- **Maps that induce isomorphisms over a subset**: `q⁻¹(C) → C` induces bijections
`Ȟⁿ(C, K ∩ C; M) → Ȟⁿ(q⁻¹(C), q⁻¹(K ∩ C); M)` for all `n < N`. -/
def IsBijectiveOver (N : ℕ) (C : Set B) : Prop :=
  ∀ n < N, Function.Bijective (cohomologyMap .rel M n (hq.restrictPreimage (s := C))
    (punit_equivariant _) (subset_rfl : C.restrictPreimage q ⁻¹' (Subtype.val ⁻¹' K) ⊆ _)).hom

variable {M K} {N : ℕ}

/-- **Disjoint unions**: if `C` is the union of pairwise disjoint relatively open sets over which
`q` induces isomorphisms, then `q` induces isomorphisms over `C`. -/
theorem isBijectiveOver_of_disjoint_open {S : Type*} {C : Set B} {U : S → Set C}
    (hU : ∀ s, IsOpen (U s)) (hcov : ⋃ s, U s = univ)
    (hd : Pairwise fun s t => Disjoint (U s) (U t))
    (H : ∀ s, IsBijectiveOver M hq K N (Subtype.val '' U s)) : IsBijectiveOver M hq K N C := by
  intro n hn
  refine bijective_cohomologyMap_of_disjoint_open hU hcov hd hq.restrictPreimage fun s => ?_
  let e' : ↥(C.restrictPreimage q ⁻¹' U s) ≃ₜ ↥(q ⁻¹' (Subtype.val '' U s)) :=
    { toFun := fun y => ⟨y.1.1, _, y.2, rfl⟩
      invFun := fun y => ⟨⟨y.1, by obtain ⟨z, -, h⟩ := y.2; exact (h ▸ z.2 : q y.1 ∈ C)⟩, by
        obtain ⟨z, hz, h⟩ := y.2
        exact mem_of_eq_of_mem (x := C.restrictPreimage q ⟨y.1, _⟩) (Subtype.ext h.symm) hz⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact bijective_cohomologyMap_of_homeomorph M n e' (imageValHomeomorph (U s))
    hq.restrictPreimage.restrictPreimage hq.restrictPreimage (fun _ => rfl) rfl (H s n hn)

theorem isBijectiveOver_empty : IsBijectiveOver M hq K N ∅ :=
  isBijectiveOver_of_disjoint_open hq (S := PEmpty.{1}) (U := fun s => s.elim) (fun s => s.elim)
    (Subsingleton.elim _ _) (fun s => s.elim) fun s => s.elim

variable [T2Space Y] [ParacompactSpace Y] [T2Space B] [ParacompactSpace B]

/-- **Naturality of the Mayer–Vietoris connecting map** of two closed subsets for `q : Y → B`. -/
theorem cohomologyMap_unionConnecting (hK : IsClosed K) {P Q : Set B} (hP : IsClosed P)
    (hQ : IsClosed Q) (hK' : IsClosed (q ⁻¹' K)) (hP' : IsClosed (q ⁻¹' P))
    (hQ' : IsClosed (q ⁻¹' Q)) (n : ℕ)
    (z : cohomology PUnit.{1} ↥(P ∩ Q) (Subtype.val ⁻¹' K) M n) :
    (cohomologyMap .rel M (n + 1) (hq.restrictPreimage (s := P ∪ Q)) (punit_equivariant _)
        (subset_rfl : (P ∪ Q).restrictPreimage q ⁻¹' (Subtype.val ⁻¹' K) ⊆ _)).hom
        ((unionConnecting hK hP hQ M n).hom z) =
      (unionConnecting hK' hP' hQ' M n).hom ((cohomologyMap .rel M n
        (hq.restrictPreimage (s := P ∩ Q)) (punit_equivariant _)
        (subset_rfl : (P ∩ Q).restrictPreimage q ⁻¹' (Subtype.val ⁻¹' K) ⊆ _)).hom z) := by
  have : ParacompactSpace ↥(P ∪ Q) := (hP.union hQ).isClosedEmbedding_subtypeVal.paracompactSpace
  have : ParacompactSpace ↥(q ⁻¹' P ∪ q ⁻¹' Q) :=
    (hP'.union hQ').isClosedEmbedding_subtypeVal.paracompactSpace
  let f : ↥(q ⁻¹' P ∪ q ⁻¹' Q) → ↥(P ∪ Q) := (P ∪ Q).restrictPreimage q
  have hf : Continuous f := hq.restrictPreimage
  have hf₁ : MapsTo f (Subtype.val ⁻¹' (q ⁻¹' P)) (Subtype.val ⁻¹' P) := fun _ hx => hx
  have hf₂ : MapsTo f (Subtype.val ⁻¹' (q ⁻¹' Q)) (Subtype.val ⁻¹' Q) := fun _ hx => hx
  have key := mvConnecting_naturality (hK.preimage continuous_subtype_val)
    (hP.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val)
    (hK'.preimage continuous_subtype_val) (hP'.preimage continuous_subtype_val)
    (hQ'.preimage continuous_subtype_val) M n hf (fun _ hx => hx)
    (eq_univ_of_forall fun x => x.2) (eq_univ_of_forall fun x => x.2) hf₁ hf₂
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key)
    ((unionInterEquiv K M n P Q).symm z)).trans ?_
  change (mvConnecting _ _ _ _ M n).hom _ = (mvConnecting _ _ _ _ M n).hom
    ((unionInterEquiv (q ⁻¹' K) M n (q ⁻¹' P) (q ⁻¹' Q)).symm _)
  congr 1
  exact cohomologyMap_apply_eq_apply (hf.restrict (hf₁.inter_inter hf₂))
    (unionInterHomeomorph P Q).symm.continuous
    (unionInterHomeomorph (q ⁻¹' P) (q ⁻¹' Q)).symm.continuous
    (hq.restrictPreimage (s := P ∩ Q)) (fun _ => rfl) _ _ _ _ z

/-- **Unions of two closed sets**: if `q` induces isomorphisms over the closed sets `P`, `Q` and
`P ∩ Q`, then over `P ∪ Q`. -/
theorem IsBijectiveOver.union (hK : IsClosed K) {P Q : Set B} (hP : IsClosed P) (hQ : IsClosed Q)
    (h₁ : IsBijectiveOver M hq K N P) (h₂ : IsBijectiveOver M hq K N Q)
    (h₃ : IsBijectiveOver M hq K N (P ∩ Q)) : IsBijectiveOver M hq K N (P ∪ Q) := by
  have hK' := hK.preimage hq
  have hP' := hP.preimage hq
  have hQ' := hQ.preimage hq
  -- the maps of the Mayer–Vietoris sequences
  let φ : ∀ (C : Set B) (n : ℕ), cohomology PUnit.{1} C (Subtype.val ⁻¹' K) M n →ₗ[R]
      cohomology PUnit.{1} ↥(q ⁻¹' C) (Subtype.val ⁻¹' (q ⁻¹' K)) M n := fun C n =>
    (cohomologyMap .rel M n (hq.restrictPreimage (s := C)) (punit_equivariant _)
      (subset_rfl : C.restrictPreimage q ⁻¹' (Subtype.val ⁻¹' K) ⊆ _)).hom
  have hφ : ∀ {C C' : Set B} (h : C' ⊆ C) n x, φ C' n ((subsetRestrict K M n h).hom x) =
      (subsetRestrict (q ⁻¹' K) M n (preimage_mono (f := q) h)).hom (φ C n x) := fun h n x =>
    cohomologyMap_apply_eq_apply (hq.restrictPreimage (s := _)) (continuous_inclusion h)
      (continuous_inclusion (preimage_mono (f := q) h)) (hq.restrictPreimage (s := _))
      (fun _ => rfl) (subset_refl _) (subset_refl _) (subset_refl _) (subset_refl _) x
  have s₁ : ∀ n, (unionToProd (q ⁻¹' K) M n (q ⁻¹' P) (q ⁻¹' Q)) ∘ₗ φ (P ∪ Q) n =
      (φ P n).prodMap (φ Q n) ∘ₗ unionToProd K M n P Q := fun n => LinearMap.ext fun x =>
    Prod.ext (hφ subset_union_left n x).symm (hφ subset_union_right n x).symm
  have s₂ : ∀ n, (prodToInter (q ⁻¹' K) M n (q ⁻¹' P) (q ⁻¹' Q)) ∘ₗ (φ P n).prodMap (φ Q n) =
      φ (P ∩ Q) n ∘ₗ prodToInter K M n P Q := fun n => LinearMap.ext fun ⟨x, y⟩ => by
    have a := hφ (inter_subset_left : P ∩ Q ⊆ P) n x
    have b := hφ (inter_subset_right : P ∩ Q ⊆ Q) n y
    refine Eq.trans ?_ ((map_add (φ (P ∩ Q) n) _ _).trans
      (congrArg₂ (· + ·) a ((map_neg (φ (P ∩ Q) n) _).trans (congrArg _ b)))).symm
    rfl
  have s₃ : ∀ n, (unionConnecting hK' hP' hQ' M n).hom ∘ₗ φ (P ∩ Q) n =
      φ (P ∪ Q) (n + 1) ∘ₗ (unionConnecting hK hP hQ M n).hom := fun n => LinearMap.ext fun z =>
    (cohomologyMap_unionConnecting hq hK hP hQ hK' hP' hQ' n z).symm
  intro n hn
  have hprod : ∀ m < N, Function.Bijective ((φ P m).prodMap (φ Q m)) := fun m hm =>
    (h₁ m hm).prodMap (h₂ m hm)
  cases n with
  | zero =>
    constructor
    · refine Function.Injective.of_comp (f := unionToProd (q ⁻¹' K) M 0 (q ⁻¹' P) (q ⁻¹' Q)) ?_
      have := (hprod 0 hn).1.comp (injective_unionToProd_zero hK hP hQ M)
      exact (congrArg Function.Injective (funext (LinearMap.congr_fun (s₁ 0)))).mpr this
    · intro y
      obtain ⟨x, hx⟩ := (hprod 0 hn).2 (unionToProd (q ⁻¹' K) M 0 (q ⁻¹' P) (q ⁻¹' Q) y)
      have hx0 : prodToInter K M 0 P Q x = 0 := (h₃ 0 hn).1 <| by
        refine (LinearMap.congr_fun (s₂ 0) x).symm.trans ?_
        refine (congrArg (prodToInter (q ⁻¹' K) M 0 (q ⁻¹' P) (q ⁻¹' Q)) hx).trans ?_
        exact ((exact_unionToProd_prodToInter hK' hP' hQ' M 0).apply_apply_eq_zero y).trans
          (map_zero _).symm
      obtain ⟨z, rfl⟩ := (exact_unionToProd_prodToInter hK hP hQ M 0 x).1 hx0
      exact ⟨z, injective_unionToProd_zero hK' hP' hQ' M
        ((LinearMap.congr_fun (s₁ 0) z).trans hx)⟩
  | succ n =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ _ _ _ _ _ (s₂ n) (s₃ n) (s₁ (n + 1)) (s₂ (n + 1))
      (exact_prodToInter_unionConnecting hK hP hQ M n)
      (exact_unionConnecting_unionToProd hK hP hQ M n)
      (exact_unionToProd_prodToInter hK hP hQ M (n + 1))
      (exact_prodToInter_unionConnecting hK' hP' hQ' M n)
      (exact_unionConnecting_unionToProd hK' hP' hQ' M n)
      (exact_unionToProd_prodToInter hK' hP' hQ' M (n + 1))
      (hprod n (by omega)).2 (h₃ n (by omega)) (hprod (n + 1) hn) (h₃ (n + 1) hn).1

/-- **Finite closed coverings**: if `q` induces isomorphisms over all closed subsets of finitely
many closed sets `F k`, then over all closed subsets of their union. -/
theorem isBijectiveOver_of_finite_closed_cover (hK : IsClosed K) {ι : Type*} (s : Finset ι)
    {F : ι → Set B} (hF : ∀ k, IsClosed (F k))
    (H : ∀ k ∈ s, ∀ D, IsClosed D → D ⊆ F k → IsBijectiveOver M hq K N D) (C : Set B)
    (hC : IsClosed C) (hCF : C ⊆ ⋃ k ∈ s, F k) : IsBijectiveOver M hq K N C := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    obtain rfl : C = ∅ := subset_empty_iff.1 (by simpa using hCF)
    exact isBijectiveOver_empty hq
  | insert a s _ ih =>
    have ih' := ih fun k hk => H k (Finset.mem_insert_of_mem hk)
    have hs : IsClosed (⋃ k ∈ s, F k) := s.finite_toSet.isClosed_biUnion fun k _ => hF k
    have hCu : C = C ∩ F a ∪ C ∩ ⋃ k ∈ s, F k := by
      rw [← inter_union_distrib_left, ← Finset.set_biUnion_insert, inter_eq_left.2 hCF]
    rw [hCu]
    refine IsBijectiveOver.union hq hK (hC.inter (hF a)) (hC.inter hs)
      (H a (Finset.mem_insert_self _ _) _ (hC.inter (hF a)) inter_subset_right)
      (ih' _ (hC.inter hs) inter_subset_right)
      (ih' _ ((hC.inter (hF a)).inter (hC.inter hs)) (inter_subset_right.trans inter_subset_right))

/-- **Maps that induce isomorphisms locally**: let `q : Y → B` be a map of paracompact Hausdorff
spaces, `K` and `C` closed in `B` and `C` finitistic. If every point of `C` has a neighbourhood `W`
such that `q` induces isomorphisms over all closed subsets of `W ∩ C`, then `q` induces
isomorphisms over `C`. -/
theorem isBijectiveOver_of_local (hK : IsClosed K) {C : Set B} (hC : IsClosed C)
    (hfin : Finitistic C) (H : ∀ x ∈ C, ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ D, IsClosed D → D ⊆ C → D ⊆ W →
      IsBijectiveOver M hq K N D) : IsBijectiveOver M hq K N C := by
  have : ParacompactSpace C := hC.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨d, F, hF, hFu, hFp⟩ := hfin.exists_closed_cover
    (fun W => ∀ D : Set B, IsClosed D → D ⊆ Subtype.val '' W → IsBijectiveOver M hq K N D)
    (fun x => by
      obtain ⟨W, hW, hx, h⟩ := H x.1 x.2
      refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, hx, fun D hD hDW => ?_⟩
      refine h D hD (hDW.trans ?_) (hDW.trans ?_)
      · rintro _ ⟨y, -, rfl⟩
        exact y.2
      · rintro _ ⟨y, hy, rfl⟩
        exact hy)
    (fun W W' _ hWW h D hD hDW => h D hD (hDW.trans (image_mono hWW)))
    (fun 𝒲 h𝒲 hd D hD hDW => by
      have hDC : D ⊆ C := hDW.trans (by rintro _ ⟨y, -, rfl⟩; exact y.2)
      let U : 𝒲 → Set D := fun W => inclusion hDC ⁻¹' W.1
      have hU : ∀ W, IsOpen (U W) := fun W =>
        (h𝒲 W.1 W.2).1.preimage (continuous_inclusion hDC)
      have hcov : ⋃ W, U W = univ := eq_univ_of_forall fun x => by
        obtain ⟨y, ⟨W, hW, hy⟩, hyx⟩ := hDW x.2
        exact mem_iUnion.2 ⟨⟨W, hW⟩, show inclusion hDC x ∈ W from
          mem_of_eq_of_mem (Subtype.ext hyx.symm) hy⟩
      have hdU : Pairwise fun W W' => Disjoint (U W) (U W') := fun W W' h =>
        (hd W.2 W'.2 (Subtype.coe_injective.ne h)).preimage _
      refine isBijectiveOver_of_disjoint_open hq hU hcov hdU fun W =>
        (h𝒲 W.1 W.2).2 _ (hD.isClosedMap_subtype_val _ ?_) ?_
      · rw [← isOpen_compl_iff, show (U W)ᶜ = ⋃ W' : {W' // W' ≠ W}, U W'.1 from ?_]
        · exact isOpen_iUnion fun W' => hU _
        · ext x
          refine ⟨fun hx => ?_, fun hx hx' => ?_⟩
          · obtain ⟨W', hW'⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
            exact mem_iUnion.2 ⟨⟨W', fun h => hx (h ▸ hW')⟩, hW'⟩
          · obtain ⟨W', hW'⟩ := mem_iUnion.1 hx
            exact disjoint_left.1 (hdU W'.2) hW' hx'
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, hx, rfl⟩)
  refine isBijectiveOver_of_finite_closed_cover hq hK Finset.univ
    (F := fun k => Subtype.val '' F k) (fun k => hC.isClosedMap_subtype_val _ (hF k))
    (fun k _ D hD hDF => ?_) C hC fun x hx => ?_
  · obtain ⟨W, -, hW, h⟩ := hFp k
    exact h D hD (hDF.trans (image_mono hW))
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hFu.ge (mem_univ (⟨x, hx⟩ : C)))
    exact mem_iUnion₂.2 ⟨k, Finset.mem_univ k, _, hk, rfl⟩

end TopComb.Cech
