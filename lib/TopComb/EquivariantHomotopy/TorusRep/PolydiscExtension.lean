module

public import TopComb.EquivariantHomotopy.TorusRep.Polydisc
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Equivariant maps on the polydisc of a sum of characters

For characters `χ₁, …, χ_m` of a compact abelian group `T` and a closed subgroup `H`, an `H`-map
from the boundary of `D^q × D(ℂ_{χ₁}) × ⋯ × D(ℂ_{χ_m})` to a `T`-space `Y` extends if every fixed
set `Y^L`, `L ≤ H` closed, has the extension property for disks of dimension at most
`q + 2 |{i | L ≤ ker χ_i}|`, the dimension of the fixed set of `L` in the source. This is the
obstruction theory of T. tom Dieck, *Transformation Groups*, II.4, for balls of representations.

* `TopComb.TorusRep.extends_polydisc`: the extension from the boundary;
* `TopComb.TorusRep.extends_punctured`: the extension from the boundary and the center;
* `TopComb.TorusRep.extends_sphere`: the extension over the boundary of the polydisc.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb.TorusRep

/-- **The extension property for disks**: every map `S^{p-1} → Z` extends to `D^p`. -/
def DiskExtension (Z : Type*) [TopologicalSpace Z] (p : ℕ) : Prop :=
  ∀ a : C(CubeDisk.boundary p, Z), ∃ F : C(CubeDisk p, Z), ∀ x : CubeDisk.boundary p, F x = a x

section Subgroups

/-- A closed subgroup of the circle is the whole circle or the group of the `n`-th roots of
unity. -/
theorem circle_subgroup {K : Subgroup Circle} (hK : IsClosed (K : Set Circle)) :
    K = ⊤ ∨ ∃ n : ℕ, 0 < n ∧ (∀ z ∈ K, z ^ n = 1) ∧ Circle.exp (2 * Real.pi / n) ∈ K := by
  by_cases h : K = ⊤
  · exact .inl h
  obtain ⟨m, hm, hKm⟩ := Cech.exists_pow_eq_one_of_isClosed_circle hK h
  have : Finite K := (Set.Finite.subset (Set.finite_coe_iff.mp (Cech.finite_circleRoots hm))
    fun z hz => Cech.mem_circleRoots.mpr (hKm z hz)).to_subtype
  let n := Nat.card K
  have hn : 0 < n := Nat.card_pos
  have hKn (z : Circle) (hz : z ∈ K) : z ^ n = 1 := by
    have := pow_card_eq_one' (x := (⟨z, hz⟩ : K))
    exact congrArg Subtype.val this
  refine .inr ⟨n, hn, hKn, ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  -- the embedding of `K` in the group of roots of unity is onto
  let φ : K → rootsOfUnity n ℂ := fun z => ⟨Circle.toUnits z.1, by
    rw [mem_rootsOfUnity, ← map_pow, hKn _ z.2, map_one]⟩
  have hφ : Function.Injective φ := fun z z' h => by
    have h1 := congrArg (fun u : rootsOfUnity n ℂ => ((u : ℂˣ) : ℂ)) h
    exact Subtype.ext (Circle.ext h1)
  have hφ' : Function.Surjective φ := by
    refine ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hφ, ?_⟩).2
    rw [Complex.card_rootsOfUnity]
  have h2 : Circle.exp (2 * Real.pi / n) ^ n = 1 := by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
      Circle.exp_two_pi]
  obtain ⟨z, hz⟩ := hφ' ⟨Circle.toUnits (Circle.exp (2 * Real.pi / n)), by
    rw [mem_rootsOfUnity, ← map_pow, h2, map_one]⟩
  have h3 := congrArg (fun u : rootsOfUnity n ℂ => ((u : ℂˣ) : ℂ)) hz
  have h4 : z.1 = Circle.exp (2 * Real.pi / n) := Circle.ext h3
  exact h4 ▸ z.2

end Subgroups

variable {T : Type*} [CommGroup T] [TopologicalSpace T]

omit [TopologicalSpace T] in
/-- Transport of the extension property along an equivariant homeomorphism. -/
theorem Extends.congr {H : Subgroup T} {P P' : Type*} [TopologicalSpace P] [MulAction T P]
    [TopologicalSpace P'] [MulAction T P'] {S : Set P} {S' : Set P'} {Y : Type*}
    [TopologicalSpace Y] [MulAction T Y] (h : Extends H P S Y) (e : P ≃ₜ P')
    (he : ∀ (g : T) p, e (g • p) = g • e p) (hS : ∀ p, e p ∈ S' ↔ p ∈ S) : Extends H P' S' Y := by
  intro f hf hfH
  have he' (g : T) (p : P') : e.symm (g • p) = g • e.symm p :=
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  obtain ⟨F, hF, hFf⟩ := h (f ∘ e) (hf.comp e.continuous.continuousOn fun p hp => (hS p).mpr hp)
    fun g hg p hp => by
      rw [Function.comp_apply, he, hfH g hg _ ((hS p).mpr hp)]
      rfl
  refine ⟨F.comp (e.symm : C(P', P)), fun g hg p => ?_, fun p hp => ?_⟩
  · change F (e.symm (g • p)) = g • F (e.symm p)
    rw [he', hF g hg]
  · change F (e.symm p) = f p
    rw [hFf _ ((hS _).mp (by rwa [e.apply_symm_apply])), Function.comp_apply, e.apply_symm_apply]

omit [TopologicalSpace T] in
/-- The extension property depends only on the set. -/
theorem Extends.congr_set {H : Subgroup T} {P : Type*} [TopologicalSpace P] [MulAction T P]
    {S S' : Set P} {Y : Type*} [TopologicalSpace Y] [MulAction T Y] (h : Extends H P S Y)
    (hS : S' = S) : Extends H P S' Y := hS ▸ h

section Step

variable [CompactSpace T] {P Y : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [MulAction T P] [ContinuousSMul T P] [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y]
  {H : Subgroup T} {S S₀ : Set P}

/-- **The induction step**: from `P` to the product of `P` with the disc of a character `χ`. -/
theorem Extends.succ (hH : IsClosed (H : Set T)) (χ : T →ₜ* Circle)
    (hS : ∀ h ∈ H, ∀ p, h • p ∈ S ↔ p ∈ S) (hSc : IsClosed S)
    (hSS₀ : S ⊆ S₀) (h₀ : Extends H P S₀ Y)
    (h₁ : Extends (H ⊓ χ.toMonoidHom.ker) (Triv I × P) (cylBoundary S) Y)
    (h₂ : (∀ c, ∃ h ∈ H, χ h = c) ∨
      Extends (H ⊓ χ.toMonoidHom.ker) (Triv I × Triv I × P) (cylBoundary (cylBoundary S)) Y) :
    Extends H (P × CharDisc χ)
      {p | p.1 ∈ S ∨ ‖(show Disc from p.2).1‖ = 1 ∨ p.2 = zero ∧ p.1 ∈ S₀} Y := by
  classical
  intro f hf hfH
  have hstep : Extends H (P × CharDisc χ) (discBoundary S χ) Y := by
    rcases h₂ with h | h
    · exact exists_extend_step_of_surjective hH χ hS h h₁
    · rcases circle_subgroup (K := H.map χ.toMonoidHom)
        (hH.isCompact.image χ.continuous).isClosed with h' | ⟨n, hn, hχ, h₀, hh₀, hχ₀⟩
      · refine exists_extend_step_of_surjective hH χ hS (fun c => ?_) h₁
        have hc : c ∈ H.map χ.toMonoidHom := by rw [h']; trivial
        exact hc
      · exact exists_extend_step_of_finite hH χ hS hSc hn (fun h hh => hχ _ ⟨h, hh, rfl⟩) hh₀ hχ₀
          h₁ h
  have hzero (h : T) : h • (show CharDisc χ from zero) = zero := rot_zero _
  -- the map on the center
  obtain ⟨F₀, hF₀, hF₀f⟩ := h₀ (fun p => f (p, zero))
    (hf.comp (by fun_prop : Continuous fun p : P => ((p, zero) : P × CharDisc χ)).continuousOn
      fun p hp => .inr (.inr ⟨rfl, hp⟩)) (fun h hh p hp => by
        rw [← hfH h hh _ (.inr (.inr ⟨rfl, hp⟩))]
        exact congrArg f (Prod.ext rfl (hzero h).symm))
  let g : P × CharDisc χ → Y := fun p => if p.2 = zero then F₀ p.1 else f p
  have hg₀ (p : P × CharDisc χ) (hp : p.2 = zero) : g p = F₀ p.1 := ite_eq_left hp
  have hg₁ (p : P × CharDisc χ) (hp : p.1 ∈ S ∨ ‖(show Disc from p.2).1‖ = 1) : g p = f p := by
    by_cases h : p.2 = zero
    · have hp' : p.1 ∈ S := hp.resolve_right fun h' => by
        rw [h] at h'
        simp [zero] at h'
      rw [hg₀ p h, hF₀f _ (hSS₀ hp')]
      exact congrArg f (Prod.ext rfl h.symm)
    · exact ite_eq_right h
  have hgc : ContinuousOn g (discBoundary S χ) := by
    have c₀ : IsClosed {p : P × CharDisc χ | p.2 = zero} :=
      isClosed_singleton.preimage continuous_snd
    have c₁ : IsClosed {p : P × CharDisc χ | p.1 ∈ S ∨ ‖(show Disc from p.2).1‖ = 1} :=
      (hSc.preimage continuous_fst).union (isClosed_eq
        ((continuous_norm.comp continuous_subtype_val).comp continuous_snd) continuous_const)
    refine (ContinuousOn.union_of_isClosed (s := {p : P × CharDisc χ | p.1 ∈ S ∨
      ‖(show Disc from p.2).1‖ = 1}) (t := {p | p.2 = zero}) ?_ ?_ c₁ c₀).mono ?_
    · refine ContinuousOn.congr (hf.mono ?_) hg₁
      exact fun p hp => Or.imp_right Or.inl hp
    · exact (F₀.continuous.comp continuous_fst).continuousOn.congr hg₀
    · rintro p (h | h | h)
      exacts [.inl (.inl h), .inl (.inr h), .inr h]
  obtain ⟨F, hF, hFg⟩ := hstep g hgc (by
    rintro h hh p hp
    have key (hp : p.1 ∈ S ∨ ‖(show Disc from p.2).1‖ = 1) : g (h • p) = h • g p := by
      rw [hg₁ p hp, hg₁ (h • p) (hp.imp (hS h hh _).mpr fun h' => (norm_rot _ _).trans h'),
        hfH h hh p (hp.imp_right .inl)]
    rcases hp with hp | hp | hp
    · exact key (.inl hp)
    · exact key (.inr hp)
    · have h1 : (h • p).2 = zero := (congrArg (h • ·) hp).trans (hzero h)
      rw [hg₀ p hp, hg₀ _ h1]
      exact hF₀ h hh p.1)
  refine ⟨F, hF, ?_⟩
  rintro p (hp | hp | ⟨hp, hp'⟩)
  · exact (hFg p (.inl hp)).trans (hg₁ p (.inl hp))
  · exact (hFg p (.inr (.inl hp))).trans (hg₁ p (.inr hp))
  · rw [hFg p (.inr (.inr hp)), hg₀ p hp, hF₀f _ hp']
    exact congrArg f (Prod.ext rfl hp.symm)

end Step

section Polydisc

variable {m : ℕ}

/-- The polydisc, the product of the unit discs of the characters `χ₁, …, χ_m`. -/
abbrev Poly (χ : Fin m → T →ₜ* Circle) : Type := ∀ i, CharDisc (χ i)

/-- The absolute value of a coordinate. -/
def size {χ : Fin m → T →ₜ* Circle} (w : Poly χ) (i : Fin m) : ℝ := ‖(show Disc from w i).1‖

theorem continuous_size {χ : Fin m → T →ₜ* Circle} (i : Fin m) :
    Continuous fun w : Poly χ => size w i :=
  (continuous_norm.comp continuous_subtype_val).comp (continuous_apply i)

theorem size_smul {χ : Fin m → T →ₜ* Circle} (g : T) (w : Poly χ) (i : Fin m) :
    size (g • w) i = size w i := norm_rot _ _

/-- The boundary of `D^q × P` for the polydisc `P`. -/
def polyBoundary (q : ℕ) (χ : Fin m → T →ₜ* Circle) : Set (Triv (CubeDisk q) × Poly χ) :=
  {p | p.1 ∈ CubeDisk.boundary q ∨ ∃ i, size p.2 i = 1}

theorem isClosed_polyBoundary (q : ℕ) (χ : Fin m → T →ₜ* Circle) :
    IsClosed (polyBoundary q χ) := by
  have h₀ : IsClosed {p : Triv (CubeDisk q) × Poly χ | p.1 ∈ CubeDisk.boundary q} :=
    (CubeDisk.isClosed_boundary q).preimage continuous_fst
  have h : {p : Triv (CubeDisk q) × Poly χ | ∃ i, size p.2 i = 1} =
      ⋃ i, {p | size p.2 i = 1} := by ext; simp
  have h₁ : IsClosed {p : Triv (CubeDisk q) × Poly χ | ∃ i, size p.2 i = 1} := by
    rw [h]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq ((continuous_size i).comp continuous_snd) continuous_const
  exact h₀.union h₁

theorem smul_mem_polyBoundary {q : ℕ} {χ : Fin m → T →ₜ* Circle} (g : T)
    (p : Triv (CubeDisk q) × Poly χ) : g • p ∈ polyBoundary q χ ↔ p ∈ polyBoundary q χ :=
  or_congr Iff.rfl (exists_congr fun i => by rw [Prod.smul_snd, size_smul])

/-- The number of characters which are trivial on `L`: the complex dimension of the fixed set. -/
def count (χ : Fin m → T →ₜ* Circle) (L : Subgroup T) : ℕ :=
  open Classical in ∑ i, if L ≤ (χ i).toMonoidHom.ker then 1 else 0

theorem count_succ (χ : Fin (m + 1) → T →ₜ* Circle) (L : Subgroup T) :
    count χ L = (open Classical in if L ≤ (χ 0).toMonoidHom.ker then 1 else 0) +
      count (fun i => χ i.succ) L := by
  classical
  exact Fin.sum_univ_succ _

/-- The last factor of the polydisc. -/
def consHomeomorph (Q : Type*) [TopologicalSpace Q] (χ : Fin (m + 1) → T →ₜ* Circle) :
    (Triv Q × Poly fun i => χ i.succ) × CharDisc (χ 0) ≃ₜ Triv Q × Poly χ where
  toFun p := (p.1.1, Fin.cons p.2 p.1.2)
  invFun p := ((p.1, fun i => p.2 i.succ), p.2 0)
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Fin.cons_self_tail p.2)
  continuous_toFun := (continuous_fst.comp continuous_fst).prodMk
    (Continuous.finCons (A := fun i => CharDisc (χ i)) continuous_snd
      (continuous_snd.comp continuous_fst))
  continuous_invFun := by fun_prop

theorem consHomeomorph_smul (Q : Type*) [TopologicalSpace Q] (χ : Fin (m + 1) → T →ₜ* Circle)
    (g : T) (p : (Triv Q × Poly fun i => χ i.succ) × CharDisc (χ 0)) :
    consHomeomorph Q χ (g • p) = g • consHomeomorph Q χ p :=
  Prod.ext rfl (funext fun i => Fin.cases rfl (fun _ => rfl) i)

/-- The product of the cube with an interval. -/
def cylHomeomorph (q : ℕ) (R : Type*) [TopologicalSpace R] :
    Triv I × Triv (CubeDisk q) × R ≃ₜ Triv (CubeDisk (q + 1)) × R where
  toFun p := ((cubeSuccHomeomorph q).symm (p.1, p.2.1), p.2.2)
  invFun p := ((cubeSuccHomeomorph q p.1).1, (cubeSuccHomeomorph q p.1).2, p.2)
  left_inv p := by
    have h := (cubeSuccHomeomorph q).apply_symm_apply (p.1, p.2.1)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (Prod.ext h₂ rfl)
  right_inv p := Prod.ext ((cubeSuccHomeomorph q).symm_apply_apply p.1) rfl
  continuous_toFun := ((cubeSuccHomeomorph q).symm.continuous.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  continuous_invFun := by
    have h := (cubeSuccHomeomorph q).continuous.comp
      (continuous_fst (X := CubeDisk (q + 1)) (Y := R))
    exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).prodMk continuous_snd)

theorem cylHomeomorph_mem (q : ℕ) (χ : Fin m → T →ₜ* Circle)
    (p : Triv I × Triv (CubeDisk q) × Poly χ) :
    cylHomeomorph q (Poly χ) p ∈ polyBoundary (q + 1) χ ↔ p ∈ cylBoundary (polyBoundary q χ) := by
  have h : (cubeSuccHomeomorph q).symm (p.1, p.2.1) ∈ CubeDisk.boundary (q + 1) ↔
      p.1 = (0 : I) ∨ p.1 = (1 : I) ∨ p.2.1 ∈ CubeDisk.boundary q := by
    rw [← cubeSuccHomeomorph_mem_iff, Homeomorph.apply_symm_apply]
    rfl
  change ((cubeSuccHomeomorph q).symm (p.1, p.2.1) ∈ CubeDisk.boundary (q + 1) ∨ _) ↔
    p.1 = (0 : I) ∨ p.1 = (1 : I) ∨ (p.2.1 ∈ CubeDisk.boundary q ∨ _)
  rw [h, or_assoc, or_assoc]
  exact Iff.rfl

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]

/-- The extension over a cylinder is an extension over a cube of higher dimension. -/
theorem Extends.cylinder {q : ℕ} {χ : Fin m → T →ₜ* Circle} {H : Subgroup T}
    (h : Extends H (Triv (CubeDisk (q + 1)) × Poly χ) (polyBoundary (q + 1) χ) Y) :
    Extends H (Triv I × Triv (CubeDisk q) × Poly χ) (cylBoundary (polyBoundary q χ)) Y :=
  h.congr (cylHomeomorph q (Poly χ)).symm (fun g p => rfl) fun p => by
    rw [← cylHomeomorph_mem, Homeomorph.apply_symm_apply]

theorem Extends.cylinder₂ {q : ℕ} {χ : Fin m → T →ₜ* Circle} {H : Subgroup T}
    (h : Extends H (Triv (CubeDisk (q + 2)) × Poly χ) (polyBoundary (q + 2) χ) Y) :
    Extends H (Triv I × Triv I × Triv (CubeDisk q) × Poly χ)
      (cylBoundary (cylBoundary (polyBoundary q χ))) Y :=
  h.cylinder.congr ((Homeomorph.refl (Triv I)).prodCongr (cylHomeomorph q (Poly χ)).symm)
    (fun g p => rfl) fun p => or_congr Iff.rfl (or_congr Iff.rfl (by
      rw [← cylHomeomorph_mem]
      change cylHomeomorph q (Poly χ) ((cylHomeomorph q (Poly χ)).symm p.2) ∈ _ ↔ _
      rw [Homeomorph.apply_symm_apply]))

variable [CompactSpace T] [ContinuousSMul T Y]

/-- **Extension from the boundary.** An `H`-map from the boundary of `D^q × P` to `Y` extends if
the fixed sets `Y^L`, `L ≤ H`, have the extension property for disks of dimension at most the
dimension of the fixed set of `L`. -/
theorem extends_polydisc (χ : Fin m → T →ₜ* Circle) (q : ℕ) {H : Subgroup T}
    (hH : IsClosed (H : Set T)) (hY : ∀ L : Subgroup T, IsClosed (L : Set T) → L ≤ H →
      ∀ p ≤ q + 2 * count χ L, DiskExtension (fixedPoints L Y) p) :
    Extends H (Triv (CubeDisk q) × Poly χ) (polyBoundary q χ) Y := by
  induction m generalizing q H with
  | zero =>
    intro f hf hfH
    have hw (w : Poly χ) : w = isEmptyElim := Subsingleton.elim _ _
    let i : C(CubeDisk q, Triv (CubeDisk q) × Poly χ) :=
      ⟨fun u => (u, isEmptyElim), continuous_id.prodMk continuous_const⟩
    have hi (u : CubeDisk q) (hu : u ∈ CubeDisk.boundary q) : f (i u) ∈ fixedPoints H Y := by
      intro h
      change (h : T) • f (i u) = f (i u)
      rw [← hfH h h.2 (i u) (.inl hu)]
      exact congrArg f (Prod.ext rfl (hw _))
    obtain ⟨F, hF⟩ := hY H hH le_rfl q (Nat.le_add_right _ _)
      ⟨fun u => ⟨f (i u), hi u u.2⟩, (continuousOn_iff_continuous_domRestrict.mp
        (hf.comp i.continuous.continuousOn fun u hu => .inl hu)).subtype_mk _⟩
    refine ⟨⟨fun p => (F p.1 : Y), continuous_subtype_val.comp (F.continuous.comp continuous_fst)⟩,
      fun h hh p => ((F p.1).2 ⟨h, hh⟩).symm, ?_⟩
    rintro ⟨u, w⟩ (hu | ⟨i, -⟩)
    · rw [hw w]
      exact congrArg Subtype.val (hF ⟨u, hu⟩)
    · exact i.elim0
  | succ m ih =>
    let χ' : Fin m → T →ₜ* Circle := fun i => χ i.succ
    have hle (L : Subgroup T) : count χ' L ≤ count χ L := by
      rw [count_succ]; exact Nat.le_add_left _ _
    have hK : IsClosed ((H ⊓ (χ 0).toMonoidHom.ker : Subgroup T) : Set T) :=
      hH.inter (isClosed_singleton.preimage (χ 0).continuous)
    have hlt (L : Subgroup T) (hL : L ≤ H ⊓ (χ 0).toMonoidHom.ker) :
        count χ L = 1 + count χ' L := by
      classical
      rw [count_succ, ite_eq_left (hL.trans inf_le_right)]
    have h₀ := ih χ' q hH fun L hL hLH p hp => hY L hL hLH p (by have := hle L; omega)
    have h₁ := ih χ' (q + 1) hK fun L hL hLH p hp =>
      hY L hL (hLH.trans inf_le_left) p (by have := hlt L hLH; omega)
    have h₂ := ih χ' (q + 2) hK fun L hL hLH p hp =>
      hY L hL (hLH.trans inf_le_left) p (by have := hlt L hLH; omega)
    refine (h₀.succ hH (χ 0) (fun h _ p => smul_mem_polyBoundary h p) (isClosed_polyBoundary q χ')
      Subset.rfl h₁.cylinder (.inr h₂.cylinder₂)).congr
      (consHomeomorph (CubeDisk q) χ) (consHomeomorph_smul _ χ) fun p => ?_
    change (_ ∨ ∃ i, _) ↔ (_ ∨ ∃ i, _) ∨ _
    rw [Fin.exists_fin_succ]
    change _ ∨ size (Fin.cons p.2 p.1.2 : Poly χ) 0 = 1 ∨ (∃ i : Fin m, size p.1.2 i = 1) ↔ _
    change p.1.1 ∈ CubeDisk.boundary q ∨ ‖(show Disc from p.2).1‖ = 1 ∨ _ ↔
      _ ∨ ‖(show Disc from p.2).1‖ = 1 ∨ p.2 = zero ∧ (_ ∨ _)
    tauto

/-- The boundary of `D^q × P` together with `D^q × 0`. -/
def puncturedBoundary (q : ℕ) (χ : Fin m → T →ₜ* Circle) : Set (Triv (CubeDisk q) × Poly χ) :=
  {p | p ∈ polyBoundary q χ ∨ ∀ i, p.2 i = zero}

/-- **Extension from the boundary and the center.** An `H`-map which is given on the boundary of
`D^q × P` and on `D^q × 0` extends if the fixed sets `Y^L`, for the subgroups `L ≤ H` with a fixed
vector different from zero, have the extension property for disks of dimension at most the dimension
of the fixed set. If all characters map `H` onto the circle, one dimension less is sufficient. -/
theorem extends_punctured (χ : Fin m → T →ₜ* Circle) (q : ℕ) {H : Subgroup T}
    (hH : IsClosed (H : Set T)) (hY : ∀ L : Subgroup T, IsClosed (L : Set T) → L ≤ H →
      0 < count χ L → ∀ p ≤ q + 2 * count χ L,
        ((∀ i c, ∃ h ∈ H, χ i h = c) → p < q + 2 * count χ L) → DiskExtension (fixedPoints L Y) p) :
    Extends H (Triv (CubeDisk q) × Poly χ) (puncturedBoundary q χ) Y := by
  induction m with
  | zero =>
    intro f hf hfH
    have h : puncturedBoundary q χ = univ := eq_univ_of_forall fun p => .inr fun i => i.elim0
    rw [h] at hf hfH ⊢
    exact ⟨⟨f, continuousOn_univ.mp hf⟩, fun h hh p => hfH h hh p trivial, fun _ _ => rfl⟩
  | succ m ih =>
    let χ' : Fin m → T →ₜ* Circle := fun i => χ i.succ
    have hle (L : Subgroup T) : count χ' L ≤ count χ L := by
      rw [count_succ]; exact Nat.le_add_left _ _
    have hK : IsClosed ((H ⊓ (χ 0).toMonoidHom.ker : Subgroup T) : Set T) :=
      hH.inter (isClosed_singleton.preimage (χ 0).continuous)
    have hlt (L : Subgroup T) (hL : L ≤ H ⊓ (χ 0).toMonoidHom.ker) :
        count χ L = 1 + count χ' L := by
      classical
      rw [count_succ, ite_eq_left (hL.trans inf_le_right)]
    have h₀ := ih χ' fun L hL hLH hc p hp hps => hY L hL hLH (hc.trans_le (hle L)) p
      (by have := hle L; omega) fun hs => by
        have := hps fun i c => hs i.succ c
        have := hle L
        omega
    have h₁ := extends_polydisc (Y := Y) χ' (q + 1) hK fun L hL hLH p hp =>
      hY L hL (hLH.trans inf_le_left) (by have := hlt L hLH; omega) p
        (by have := hlt L hLH; omega) fun _ => by have := hlt L hLH; omega
    have h₂ : (∀ c, ∃ h ∈ H, χ 0 h = c) ∨ Extends (H ⊓ (χ 0).toMonoidHom.ker)
        (Triv I × Triv I × Triv (CubeDisk q) × Poly χ')
        (cylBoundary (cylBoundary (polyBoundary q χ'))) Y := by
      by_cases hs : ∀ c, ∃ h ∈ H, χ 0 h = c
      · exact .inl hs
      · exact .inr (extends_polydisc (Y := Y) χ' (q + 2) hK fun L hL hLH p hp =>
          hY L hL (hLH.trans inf_le_left) (by have := hlt L hLH; omega) p
            (by have := hlt L hLH; omega) fun h => (hs (h 0)).elim).cylinder₂
    refine (Extends.succ hH (χ 0) (fun h _ p => smul_mem_polyBoundary h p)
      (isClosed_polyBoundary q χ') (S₀ := {p | p ∈ polyBoundary q χ' ∨ ∀ i, p.2 i = zero})
      (fun _ h => Or.inl h) h₀ h₁.cylinder h₂).congr
      (consHomeomorph (CubeDisk q) χ) (consHomeomorph_smul _ χ) fun p => ?_
    change ((_ ∨ ∃ i, _) ∨ ∀ i, _) ↔ (_ ∨ ∃ i, _) ∨ _
    rw [Fin.exists_fin_succ, Fin.forall_fin_succ]
    change (p.1.1 ∈ CubeDisk.boundary q ∨ ‖(show Disc from p.2).1‖ = 1 ∨ _) ∨
      (p.2 = zero ∧ ∀ i, p.1.2 i = zero) ↔
      _ ∨ ‖(show Disc from p.2).1‖ = 1 ∨ p.2 = zero ∧ ((_ ∨ _) ∨ ∀ i, p.1.2 i = zero)
    tauto

end Polydisc

end TopComb.TorusRep
