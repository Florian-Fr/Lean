module

public import TopComb.Cohomology.CircleRelativeLinear
public import TopComb.Cohomology.PairLocalization

/-!
# Comparing the relative dimensions of a map of pairs

A map of pairs yields a ladder between the long exact sequences in
cohomology. In this ladder the absolute maps are the ones on the ambient
spaces and the subspaces. We estimate the dimension lost on the ambient
spaces by the contributions of the subspaces and the pairs. Only relative
groups need to be finite dimensional.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module

namespace TopComb.CircleRelative

variable {k : Type} [Field k]

/-- The kernel in a given degree and the cokernel in the preceding degree
have combined dimension at most r. In degree zero only the kernel occurs. -/
def Width {M N : ℕ → ModuleCat.{0} k} (f : ∀ i, M i →ₗ[k] N i) : ℕ → ℕ → Prop
  | 0, r => AtMost k (LinearMap.ker (f 0)) r
  | i + 1, r => AtMost k (LinearMap.ker (f (i+1)) × Coker (f i)) r

variable {M N P Q : ℕ → ModuleCat.{0} k} {f : ∀ i, M i →ₗ[k] N i}
    {g : ∀ i, P i →ₗ[k] Q i} {n r : ℕ}

/-- Transport along a degreewise isomorphism of maps. -/
theorem Width.transport (hf : Width f n r)
    (e : ∀ i, M i ≃ₗ[k] P i) (e' : ∀ i, N i ≃ₗ[k] Q i)
    (h : ∀ i x, g i (e i x) = e' i (f i x)) : Width g n r := by
  cases n with
  | zero => exact AtMost.equiv hf (kerEquiv (e 0) (e' 0) (h 0))
  | succ i =>
    exact AtMost.equiv hf ((kerEquiv (e _) (e' _) (h _)).prodCongr (cokerEquiv (e _) (e' _) (h _)))

/-- Transport when the first two degrees vanish and the remainder
is identified with a two-step shift. -/
theorem Width.shift (hf : Width f n r) (h₁ : Subsingleton (Q 1))
    (e : ∀ i, M i ≃ₗ[k] P (i+2)) (e' : ∀ i, N i ≃ₗ[k] Q (i+2))
    (h : ∀ i x, g (i+2) (e i x) = e' i (f i x)) : Width g (n+2) r := by
  cases n with
  | zero =>
    have : Subsingleton (Coker (g 1)) := inferInstance
    let : Unique (Coker (g 1)) := uniqueOfSubsingleton 0
    exact AtMost.equiv hf ((kerEquiv (e 0) (e' 0) (h 0)).trans LinearEquiv.prodUnique.symm)
  | succ i =>
    exact AtMost.equiv hf ((kerEquiv (e _) (e' _) (h _)).prodCongr (cokerEquiv (e _) (e' _) (h _)))

section Cohomology

open PairLocalization

local notation "𝕜" => (ModuleCat.of k k)

variable (k) (S : TopPair.{0})

private theorem exact_forget (i : ℕ) :
    Function.Exact (delta 𝕜 S i) (forget 𝕜 S (i+1)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (S.singularCohomology_exact_relative 𝕜 k 𝕜 i _ rfl)

private theorem exact_restrict (i : ℕ) :
    Function.Exact (forget 𝕜 S i) (pull 𝕜 S.map i) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (S.singularCohomology_exact_space 𝕜 k 𝕜 i)

private theorem exact_delta (i : ℕ) :
    Function.Exact (pull 𝕜 S.map i) (delta 𝕜 S i) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (S.singularCohomology_exact_subspace 𝕜 k 𝕜 i _ rfl)

/-- Splitting the relative long exact sequence over a field. No natural
choice of splitting is required. -/
theorem split_relative (i : ℕ) :
    Nonempty ((LinearMap.ker (pull 𝕜 S.map (i+1)) × Coker (pull 𝕜 S.map i))
      ≃ₗ[k] R 𝕜 S (i+1)) := by
  let u := pull 𝕜 S.map i
  let v := pull 𝕜 S.map (i+1)
  let j := forget 𝕜 S (i+1)
  let d := delta 𝕜 S i
  let Y := LinearMap.ker v × Coker u
  obtain ⟨J,hJ⟩ := exists_lift j
  obtain ⟨U,hU⟩ := exists_repr u
  let F : Y →ₗ[k] R 𝕜 S (i+1) := J.comp (v.ker.subtype.comp (LinearMap.fst _ _ _))
    + d.comp (U.comp (LinearMap.snd _ _ _))
  have hJ' (x : v.ker) : j (J x) = x := hJ _ ((exact_restrict k S _ _).mp x.2)
  have hd (z : H 𝕜 S.snd i) : j (d z) = 0 := (exact_forget k S i _).mpr ⟨z,rfl⟩
  have hF (x : Y) : j (F x) = x.1 := by
    change j (J x.1 + d (U x.2)) = _
    rw [map_add, hJ', hd, add_zero]
  refine ⟨LinearEquiv.ofBijective F ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩⟩
  · rintro ⟨x,y⟩ he
    have hx : (x : H 𝕜 S.fst (i+1)) = 0 := (hF (x,y)).symm.trans (by rw [he,map_zero])
    change J x.val + d (U y) = 0 at he
    rw [hx,map_zero,zero_add] at he
    have hy : u.range.mkQ (U y) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((exact_delta k S i _).mp he)
    exact Prod.ext (Subtype.ext hx) ((hU y).symm.trans hy)
  · intro z
    let x : v.ker := ⟨j z, (exact_restrict k S _ _).mpr ⟨z,rfl⟩⟩
    have e : j (z - J x) = 0 := by rw [map_sub, hJ']; exact sub_self _
    obtain ⟨y,hy⟩ := (exact_forget k S i _).mp e
    have hy' : U (u.range.mkQ y) - y ∈ u.range :=
      (Submodule.Quotient.eq _).mp (hU _)
    have hdy : d (U (u.range.mkQ y)) = d y := by
      rw [← sub_eq_zero, ← map_sub]
      exact (exact_delta k S i _).mpr hy'
    refine ⟨(x, u.range.mkQ y), ?_⟩
    change J x.val + d (U (u.range.mkQ y)) = z
    rw [hdy, show d y = z - J x from hy, add_sub_cancel]

/-- The kernel and cokernel bound for a restriction is precisely the
corresponding relative singular cohomology bound. -/
theorem width_iff (n r : ℕ) :
    Width (pull 𝕜 S.map) n r ↔ AtMost k (R 𝕜 S n) r := by
  cases n with
  | zero =>
    let L := (forget 𝕜 S 0).codRestrict (LinearMap.ker (pull 𝕜 S.map 0))
      (fun x => restrict_forget x)
    have hb : Function.Bijective L := by
      constructor
      · exact (injective_iff_map_eq_zero _).mpr fun x hx =>
          forget_zero_inj (congrArg Subtype.val hx)
      · intro x
        obtain ⟨z,hz⟩ := (exact_restrict k S _ _).mp x.2
        exact ⟨z,Subtype.ext hz⟩
    let e := LinearEquiv.ofBijective L hb
    exact ⟨fun h => AtMost.equiv h e.symm, fun h => h.equiv e⟩
  | succ i =>
    obtain ⟨e⟩ := split_relative k S i
    exact ⟨fun h => AtMost.equiv h e, fun h => h.equiv e.symm⟩

variable {k S} {T : TopPair.{0}}

/-- In the ladder of long exact sequences of a map of topological
pairs, the contribution from ambient spaces is bounded by the
contributions from the pairs and the subspaces. -/
theorem width_ambient (a : T ⟶ S) {s : ℕ}
    (h₁ : Width (rel 𝕜 a) n s) (h₂ : Width (pull 𝕜 (TopPair.Hom.snd a)) n r) :
    Width (pull 𝕜 (TopPair.Hom.fst a)) n (s + r) := by
  cases n with
  | zero =>
    let b := pull 𝕜 (TopPair.Hom.fst a) 0
    let j := forget 𝕜 S 0
    let v := rel 𝕜 a 0
    let w := pull 𝕜 (TopPair.Hom.snd a) 0
    obtain ⟨J,hJ⟩ := exists_lift j
    obtain ⟨P,hP⟩ := exists_project v
    let F : b.ker →ₗ[k] w.ker := ((pull 𝕜 S.map 0).comp b.ker.subtype).codRestrict _ (by
      intro x
      change pull 𝕜 (TopPair.Hom.snd a) _ (pull 𝕜 S.map _ x.val) = 0
      rw [pull_restrict, show pull 𝕜 (TopPair.Hom.fst a) 0 x.val = 0 from x.2, map_zero])
    refine (AtMost.prod h₁ h₂).inject ((P.comp (J.comp b.ker.subtype)).prod F)
      ((injective_iff_map_eq_zero _).mpr fun x hx => ?_)
    have hx₁ : P (J x) = 0 := congrArg Prod.fst hx
    have hx₂ : pull 𝕜 S.map 0 x.val = 0 := congrArg (fun y => y.2.val) hx
    have he : j (J x) = x := hJ _ ((exact_restrict k S 0 _).mp hx₂)
    have hv : v (J x) = 0 := by
      apply forget_zero_inj
      rw [← pull_forget]
      exact (congrArg b he).trans x.2
    have hj : J x = 0 := (hP _ hv).symm.trans (congrArg Subtype.val hx₁)
    exact Subtype.ext (he.symm.trans (by rw [hj,map_zero]; rfl))
  | succ i =>
    exact ladder (forget 𝕜 S i) (pull 𝕜 S.map i) (delta 𝕜 S i)
      (forget 𝕜 S (i+1)) (pull 𝕜 S.map (i+1))
      (forget 𝕜 T i) (pull 𝕜 T.map i) (delta 𝕜 T i)
      (forget 𝕜 T (i+1)) (pull 𝕜 T.map (i+1))
      (fun x => (pull_forget a x).symm) (fun x => (pull_restrict a x).symm)
      (fun x => (rel_delta a x).symm) (fun x => (pull_forget a x).symm)
      (fun x => (pull_restrict a x).symm) (exact_delta k S i) (exact_forget k S i)
      (exact_restrict k S _) (exact_restrict k T _) (exact_delta k T i)
      (exact_forget k T i) h₁ h₂

end Cohomology

end TopComb.CircleRelative
