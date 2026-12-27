module

public import TopComb.EquivariantGoreskyMacPherson.IntervalHomology

/-!
# Arrangements whose codimensions are multiples of the codimension of the maximal members

A system of subspaces is a `c`-arrangement if its maximal proper members have codimension `c` and
the codimensions of all members are multiples of `c`. The lattice of the members, ordered by
inclusion, is then the dual of a geometric lattice, and the codimension of `W x` is `c` times the
rank of the interval `[x, ⊤]` (M. Goresky, R. MacPherson, *Stratified Morse Theory*, Part III).
Hence only one degree contributes at every element `x`:

* `TopComb.FlatSystem.IsCArrangement`: the definition.
* `TopComb.FlatSystem.IsCArrangement.isLowerModularLattice`,
  `TopComb.FlatSystem.IsCArrangement.exists_height`: the lattice and its rank function.
* `TopComb.FlatSystem.IsCArrangement.subsingleton_localPart`: the part at `x` of the homology of
  the complement vanishes in all degrees different from `(c - 1) r`, where `codim (W x) = c r`.
* `TopComb.FlatSystem.IsCArrangement.bijective_restrictHomology`: for `c ≥ 2` the homology of the
  complement in degree `(c - 1) r` is the product of the homology groups of the complements of the
  local arrangements at the elements of rank `r`.
* `TopComb.FlatSystem.IsCArrangement.free_homology`: the integral homology is free.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology TopologicalSpace SSet Module TauCeti

namespace TopComb.FlatSystem

open EquivariantGM AlexanderDuality

variable {L V : Type} [Lattice L] [BoundedOrder L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {A : FlatSystem L V} {c : ℕ}

omit [BoundedOrder L] [FiniteDimensional ℝ V] in
variable (A) in
theorem space_inf (a b : L) : A.space (a ⊓ b) = A.space a ⊓ A.space b := by
  refine le_antisymm (le_inf (A.mono inf_le_left) (A.mono inf_le_right)) fun v hv => ?_
  obtain ⟨d, hda, hdb, hd⟩ := A.exists_mem_inf hv.1 hv.2
  exact A.mono (le_inf hda hdb) hd

omit [BoundedOrder L] in
variable (A) in
theorem codim_add_finrank (a : L) : A.codim a + finrank ℝ (A.space a) = finrank ℝ V :=
  Nat.sub_add_cancel (Submodule.finrank_le _)

omit [BoundedOrder L] in
theorem codim_lt {a b : L} (h : a < b) : A.codim b < A.codim a := by
  have h₁ := finrank_space_lt (A := A) h
  have h₂ := A.codim_add_finrank a
  have h₃ := A.codim_add_finrank b
  lia

omit [BoundedOrder L] in
variable (A) in
/-- The codimensions of the members of a system satisfy the semimodular inequality. -/
theorem codim_inf_add_codim_sup_le (a b : L) :
    A.codim (a ⊓ b) + A.codim (a ⊔ b) ≤ A.codim a + A.codim b := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (A.space a) (A.space b)
  rw [← A.space_inf] at h₁
  have h₂ : finrank ℝ ↥(A.space a ⊔ A.space b) ≤ finrank ℝ (A.space (a ⊔ b)) :=
    Submodule.finrank_mono (sup_le (A.mono le_sup_left) (A.mono le_sup_right))
  have h₃ := A.codim_add_finrank a
  have h₄ := A.codim_add_finrank b
  have h₅ := A.codim_add_finrank (a ⊓ b)
  have h₆ := A.codim_add_finrank (a ⊔ b)
  lia

omit [BoundedOrder L] in
variable (A) in
theorem finrank_quotient (x : L) : finrank ℝ (V ⧸ A.space x) = A.codim x := by
  have h₁ := (A.space x).finrank_quotient_add_finrank
  have h₂ := A.codim_add_finrank x
  lia

theorem restrictHomology_restrictHomology [Finite L] {F : ModuleCat.{0} ℤ} {q : ℕ} {x y z : L}
    (h : x ≤ y) (h' : y ≤ z) (c : singularHomology F q (TopCat.of (A.upperOpen x))) :
    A.restrictHomology F q h' (A.restrictHomology F q h c) =
      A.restrictHomology F q (h.trans h') c :=
  singularHomologyMap_comp_apply (TopCat.ofHom (openIncl (A.upperOpen_mono h)))
    (TopCat.ofHom (openIncl (A.upperOpen_mono h'))) c

/-- If the parts of the homology vanish at all elements above `y`, then the homology of
`A.upperOpen y` vanishes. -/
theorem subsingleton_homology_of_localPart [Finite L] (F : ModuleCat.{0} ℤ) (q : ℕ) (y : L)
    (h : ∀ z, y ≤ z → Subsingleton (A.localPart F q z)) :
    Subsingleton (singularHomology F q (TopCat.of (A.upperOpen y))) := by
  induction y using WellFoundedGT.induction with
  | ind y ih =>
    have h₁ : ∀ c, c ∈ A.localPart F q y := fun c => A.mem_localPart.2 fun z hz =>
      (ih z hz fun w hw => h w (hz.le.trans hw)).elim _ _
    refine ⟨fun a b => ?_⟩
    have h₂ := (h y le_rfl).elim ⟨a, h₁ a⟩ ⟨b, h₁ b⟩
    exact (Subtype.ext_iff.1 h₂ :)

theorem contractibleSpace_upperOpen_top [Finite L] :
    ContractibleSpace (A.upperOpen (⊤ : L)) := by
  have h : ((A.upperOpen ⊤ : Opens V) : Set V) = univ :=
    eq_univ_of_forall fun v a ha hat => absurd hat ha.not_gt
  have := (Homeomorph.setCongr h).trans (Homeomorph.Set.univ V)
  exact this.contractibleSpace

/-- The part at the largest element is the homology of a vector space. -/
theorem subsingleton_localPart_top [Finite L] (F : ModuleCat.{0} ℤ) {q : ℕ} (hq : q ≠ 0) :
    Subsingleton (A.localPart F q ⊤) := by
  have := A.contractibleSpace_upperOpen_top
  have : Subsingleton (singularHomology F q (TopCat.of (A.upperOpen (⊤ : L)))) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_of_contractibleSpace F (TopCat.of (A.upperOpen (⊤ : L))) hq)
  exact ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩

/-- The integral homology of a space in degree zero is free. -/
theorem free_singularHomology_zero (X : TopCat.{0}) :
    Module.Free ℤ (singularHomology (ModuleCat.of ℤ ℤ) 0 X) := by
  classical
  exact Module.Free.of_equiv ((TopCat.singularHomology₀Iso X (ModuleCat.of ℤ ℤ) ≪≫
    ModuleCat.coprodIsoDirectSum _).toLinearEquiv ≪≫ₗ
      (finsuppLEquivDirectSum ℤ ℤ _).symm).symm

theorem free_localPart_top_zero [Finite L] :
    Module.Free ℤ (A.localPart (ModuleCat.of ℤ ℤ) 0 (⊤ : L)) := by
  have h : ∀ c, c ∈ A.localPart (ModuleCat.of ℤ ℤ) 0 (⊤ : L) :=
    fun c => A.mem_localPart.2 fun y hy => absurd hy not_top_lt
  let f : singularHomology (ModuleCat.of ℤ ℤ) 0 (TopCat.of (A.upperOpen (⊤ : L))) ≃+
      A.localPart (ModuleCat.of ℤ ℤ) 0 (⊤ : L) :=
    { toFun := fun c => ⟨c, h c⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have := free_singularHomology_zero (TopCat.of (A.upperOpen (⊤ : L)))
  exact Module.Free.of_equiv (linearEquivOfAdd f)

/-- The property to be free does not depend on the `ℤ`-module structure of an abelian group. -/
theorem free_of_free_int {M : Type*} [AddCommGroup M] {m m' : Module ℤ M}
    (h : @Module.Free ℤ M _ _ m) : @Module.Free ℤ M _ _ m' := by
  obtain rfl : m = m' := Subsingleton.elim _ _
  exact h

/-- A module over a principal ideal domain is free if it has homomorphisms to finitely many free
modules such that the intersection of the kernels is free. -/
theorem free_of_free_iInf_ker {R I : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Finite I] {M : Type} [AddCommGroup M] [Module R M] {N : I → Type} [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] (hN : ∀ i, Module.Free R (N i)) (f : ∀ i, M →ₗ[R] N i)
    (h : Module.Free R ↥(⨅ i, LinearMap.ker (f i))) : Module.Free R M := by
  let F := LinearMap.pi f
  rw [← LinearMap.ker_pi] at h
  have h₁ : Module.Free R (LinearMap.range F) :=
    Module.Free.of_injective_of_projective_of_isPrincipalIdealRing (LinearMap.range F).subtype
      (LinearMap.range F).subtype_injective
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have h₂ : Function.Exact (LinearMap.ker F).subtype F.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  exact Module.Free.of_equiv
    (h₂.splitSurjectiveEquiv (LinearMap.ker F).subtype_injective ⟨s, hs⟩).1.symm

variable (A c) in
/-- **A `c`-arrangement**: the maximal proper subspaces have codimension `c`, and the codimensions
of all subspaces are multiples of `c`. -/
structure IsCArrangement : Prop where
  /-- the maximal proper members have codimension `c` -/
  codim_eq : ∀ a, IsCoatom a → A.codim a = c
  /-- all codimensions are multiples of `c` -/
  dvd_codim : ∀ a, c ∣ A.codim a

namespace IsCArrangement

variable (h : A.IsCArrangement c)

include h

theorem codim_add_le {a b : L} (hab : a < b) : A.codim b + c ≤ A.codim a := by
  have h₁ := codim_lt (A := A) hab
  obtain ⟨m, hm⟩ := h.dvd_codim a
  obtain ⟨n, hn⟩ := h.dvd_codim b
  rw [hm, hn] at h₁ ⊢
  have h₂ : n < m := Nat.lt_of_mul_lt_mul_left h₁
  calc c * n + c = c * (n + 1) := by ring
    _ ≤ c * m := Nat.mul_le_mul_left c h₂

theorem covBy_of_codim {a b : L} (hab : a < b) (hc : A.codim a = A.codim b + c) : a ⋖ b :=
  ⟨hab, fun d had hdb => by
    have h₁ := h.codim_add_le had
    have h₂ := codim_lt (A := A) hdb
    lia⟩

theorem codim_of_covBy [IsCoatomistic L] {a b : L} (hab : a ⋖ b) : A.codim a = A.codim b + c := by
  obtain ⟨t, ht, hat, hbt⟩ : ∃ t, IsCoatom t ∧ a ≤ t ∧ ¬ b ≤ t := by
    by_contra! hn
    obtain ⟨s, hs, hs'⟩ := isGLB_coatoms a
    exact hab.lt.not_ge (hs.2 fun t ht => hn t (hs' t ht) (hs.1 ht))
  have h₁ : b ⊓ t = a := (hab.eq_or_eq (le_inf hab.le hat) inf_le_left).resolve_right fun h' =>
    hbt (inf_eq_left.1 h')
  have h₂ := A.codim_inf_add_codim_sup_le b t
  rw [h₁, h.codim_eq t ht] at h₂
  have h₃ := h.codim_add_le hab.lt
  lia

/-- **The lattice of a `c`-arrangement**, ordered by inclusion, is lower semimodular. Together with
the assumption that every member is an intersection of maximal proper members this means that the
dual lattice is geometric. -/
theorem isLowerModularLattice [IsCoatomistic L] : IsLowerModularLattice L where
  inf_covBy_of_covBy_sup {a b} hab := by
    have h₁ := h.codim_of_covBy hab
    have h₂ := A.codim_inf_add_codim_sup_le a b
    have h₃ : a ⊓ b < b := inf_lt_right.2 fun hba => hab.lt.ne (sup_eq_left.2 hba).symm
    have h₄ := h.codim_add_le h₃
    exact h.covBy_of_codim h₃ (by lia)

/-- **The codimension is `c` times the rank.** -/
theorem exists_height [Finite L] [IsCoatomistic L] (htop : A.space ⊤ = ⊤) (x : L) :
    ∃ r : ℕ, Order.height (OrderDual.toDual x) = r ∧ A.codim x = c * r := by
  have := h.isLowerModularLattice
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    rcases eq_or_ne x ⊤ with rfl | hx
    · refine ⟨0, Order.height_bot _, ?_⟩
      rw [codim, htop, finrank_top, Nat.sub_self, mul_zero]
    · obtain ⟨y, hy, -⟩ := exists_covBy_le_of_lt (lt_top_iff_ne_top.2 hx)
      obtain ⟨r, hr, hc⟩ := ih y hy.lt
      refine ⟨r + 1, ?_, ?_⟩
      · rw [height_covBy (toDual_covBy_toDual_iff.2 hy), hr]
        rfl
      · rw [h.codim_of_covBy hy, hc]
        ring

variable [Fintype L] [IsCoatomistic L] (htop : A.space ⊤ = ⊤)

include htop

/-- **The parts of the homology of a `c`-arrangement**: the part at a proper element `x` with
`codim (W x) = c r` is zero in the degrees different from `(c - 1) r`. -/
theorem subsingleton_localPart_of_lt (F : Type) [AddCommGroup F] {x : L} (hx : x < ⊤) {r q : ℕ}
    (hr : A.codim x = c * r) (hq : q + r ≠ c * r) :
    Subsingleton (A.localPart (ModuleCat.of ℤ F) q x) := by
  have := h.isLowerModularLattice
  obtain ⟨r', h₁, h₂⟩ := h.exists_height htop x
  have h₃ := codim_pos (A := A) hx
  obtain rfl : r = r' := by
    rw [hr] at h₂ h₃
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right h₃) h₂
  obtain ⟨e, -⟩ := A.exists_localPart_equiv q F htop hx (A.codim x - q - 2 : ℤ)
    (by rw [A.finrank_quotient]; ring)
  have := subsingleton_upperInterval_cohomology ℤ F hx h₁ (d := (A.codim x - q - 2 : ℤ)) (by
    rw [hr]
    push_cast
    intro h'
    exact hq (by zify; linarith))
  exact e.injective.subsingleton

/-- The parts of the integral homology of a `c`-arrangement are free. -/
theorem free_localPart_of_lt {x : L} (hx : x < ⊤) (q : ℕ) :
    Module.Free ℤ (A.localPart (ModuleCat.of ℤ ℤ) q x) := by
  have := h.isLowerModularLattice
  obtain ⟨r, h₁, -⟩ := h.exists_height htop x
  obtain ⟨e, -⟩ := A.exists_localPart_equiv q ℤ htop hx (A.codim x - q - 2 : ℤ)
    (by rw [A.finrank_quotient]; ring)
  have := free_upperInterval_cohomology hx h₁ (A.codim x - q - 2 : ℤ)
  exact Module.Free.of_equiv (linearEquivOfAdd e.symm)

/-- **The parts of the homology of a `c`-arrangement**: the part at `x` with `codim (W x) = c r`
is zero in the degrees different from `(c - 1) r`. -/
theorem subsingleton_localPart (hc : 0 < c) (F : Type) [AddCommGroup F] {x : L} {r q : ℕ}
    (hr : A.codim x = c * r) (hq : q + r ≠ c * r) :
    Subsingleton (A.localPart (ModuleCat.of ℤ F) q x) := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · refine A.subsingleton_localPart_top _ ?_
    rw [codim, htop, finrank_top, Nat.sub_self] at hr
    have h₁ : r = 0 := (Nat.mul_eq_zero.1 hr.symm).resolve_left hc.ne'
    rintro rfl
    exact hq (by rw [h₁]; simp)
  · exact h.subsingleton_localPart_of_lt htop F (lt_top_iff_ne_top.2 hx) hr hq

/-- The parts of the integral homology of a `c`-arrangement are free. -/
theorem free_localPart (x : L) (q : ℕ) :
    Module.Free ℤ (A.localPart (ModuleCat.of ℤ ℤ) q x) := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · rcases eq_or_ne q 0 with rfl | hq
    · exact A.free_localPart_top_zero
    · have := A.subsingleton_localPart_top (ModuleCat.of ℤ ℤ) hq
      infer_instance
  · exact h.free_localPart_of_lt htop (lt_top_iff_ne_top.2 hx) q

/-- **The integral homology of the complement of a `c`-arrangement is free**, and the same is true
for the complements of the local arrangements. -/
theorem free_homology (q : ℕ) (y : L) :
    Module.Free ℤ (singularHomology (ModuleCat.of ℤ ℤ) q (TopCat.of (A.upperOpen y))) := by
  classical
  induction y using WellFoundedGT.induction with
  | ind y ih =>
    exact free_of_free_iInf_ker (I := Ioi y) (fun z => ih z z.2)
      (fun z => A.restrictHomology (ModuleCat.of ℤ ℤ) q (le_of_lt z.2))
      (free_of_free_int (h.free_localPart htop y q))

/-- For `c ≥ 2` and `q = (c - 1) r` only the elements `x` with `codim (W x) = c r` contribute to the
homology in degree `q`. -/
theorem subsingleton_localPart_of_codim_ne (hc : 2 ≤ c) (F : Type) [AddCommGroup F] {q r : ℕ}
    (hq : q + r = c * r) {x : L} (hx : A.codim x ≠ c * r) :
    Subsingleton (A.localPart (ModuleCat.of ℤ F) q x) := by
  obtain ⟨s, hs⟩ := h.dvd_codim x
  refine h.subsingleton_localPart htop (by lia) F hs fun hs' => hx ?_
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hc
  have : (1 + c) * s = (1 + c) * r := by
    zify at hq hs' ⊢
    linarith
  rw [hs, Nat.eq_of_mul_eq_mul_left (by lia) this]

/-- For `c ≥ 2`, `q = (c - 1) r` and `codim (W x) = c r` the part of the homology at `x` is the
whole group `H_q(A.upperOpen x; F)`. -/
theorem mem_localPart_of_codim (hc : 2 ≤ c) (F : Type) [AddCommGroup F] {q r : ℕ}
    (hq : q + r = c * r) {x : L} (hx : A.codim x = c * r)
    (z : singularHomology (ModuleCat.of ℤ F) q (TopCat.of (A.upperOpen x))) :
    z ∈ A.localPart (ModuleCat.of ℤ F) q x :=
  A.mem_localPart.2 fun y hy =>
    (A.subsingleton_homology_of_localPart _ q y fun _ hz =>
      h.subsingleton_localPart_of_codim_ne htop hc F hq
        (hx ▸ (codim_lt (hy.trans_le hz)).ne)).elim _ _

/-- **The homology of the complement of a `c`-arrangement**, `c ≥ 2`: for `q = (c - 1) r` the
inclusions into the complements `A.upperOpen x` of the local arrangements at the elements `x` with
`codim (W x) = c r` induce an isomorphism of `H_q(M; F)` with the product of the homology groups
`H_q(A.upperOpen x; F)`. -/
theorem bijective_restrictHomology (hc : 2 ≤ c) (F : Type) [AddCommGroup F] {q r : ℕ}
    (hq : q + r = c * r) : Function.Bijective
      (fun (z : singularHomology (ModuleCat.of ℤ F) q (TopCat.of (A.upperOpen ⊥)))
        (x : {x : L // A.codim x = c * r}) =>
          A.restrictHomology (ModuleCat.of ℤ F) q (bot_le (a := x.1)) z) := by
  classical
  obtain ⟨e, he₁, he₂⟩ := A.exists_equiv_pi_localPart (ModuleCat.of ℤ F) q htop
  have h₂ : ∀ z x, A.codim x = c * r → (e z x).1 =
      A.restrictHomology (ModuleCat.of ℤ F) q (bot_le (a := x)) z := fun z x hx =>
    he₂ z x fun y hy => (A.restrictHomology_restrictHomology bot_le hy.le z).symm.trans
      (A.mem_localPart.1 (h.mem_localPart_of_codim htop hc F hq hx _) y hy)
  constructor
  · intro z z' hz
    refine e.injective (funext fun x => ?_)
    by_cases hx : A.codim x = c * r
    · refine Subtype.ext ?_
      rw [h₂ z x hx, h₂ z' x hx]
      exact congrFun hz ⟨x, hx⟩
    · exact (h.subsingleton_localPart_of_codim_ne htop hc F hq hx).elim _ _
  · intro f
    have h₃ : ∀ x hx, f ⟨x, hx⟩ ∈ A.localPart (ModuleCat.of ℤ F) q x := fun x hx =>
      h.mem_localPart_of_codim htop hc F hq hx _
    refine ⟨e.symm fun x => if hx : A.codim x = c * r then ⟨f ⟨x, hx⟩, h₃ x hx⟩ else 0,
      funext fun x => ?_⟩
    refine (h₂ _ x.1 x.2).symm.trans ?_
    rw [e.apply_symm_apply, dite_eq_left x.2]

/-- The homology of the complement of a `c`-arrangement vanishes in all degrees that are not
multiples of `c - 1`, and above the rank of the arrangement. -/
theorem subsingleton_homology (hc : 0 < c) (F : Type) [AddCommGroup F] {q : ℕ}
    (hq : ∀ x r, A.codim x = c * r → q + r ≠ c * r) :
    Subsingleton (singularHomology (ModuleCat.of ℤ F) q (TopCat.of (A.upperOpen ⊥))) :=
  A.subsingleton_homology_of_localPart _ q ⊥ fun z _ => by
    obtain ⟨s, hs⟩ := h.dvd_codim z
    exact h.subsingleton_localPart htop hc F hs (hq z s hs)

end IsCArrangement

end TopComb.FlatSystem
