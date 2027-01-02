import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The corner of the Cartan–Leray spectral sequence

Let a group `H` act on a chain complex `K` of abelian groups by chain maps, freely in the sense
that in every degree `K` has a basis permuted freely by `H`, and let `q : K ⟶ K'` be a chain map
onto the coinvariants: `q` is surjective in every degree, `q ∘ h = q` for `h ∈ H`, and the kernel
of `q` is spanned by the elements `h x - x`. If `Hⱼ(K) = 0` for `j < n`, then

* `Hⱼ(K') = 0` for `j < n` (`SphericalRips.AttHom.isZero_homology_of_corner`);
* `q_* : Hₙ(K) ⟶ Hₙ(K')` is surjective (`SphericalRips.AttHom.homologyMap_surjective_of_corner`);
* its kernel is spanned by the classes `h_* x - x`
  (`SphericalRips.AttHom.mem_span_of_homologyMap_eq_zero`).

So `Hₙ(K')` is the module of coinvariants `Hₙ(K)_H`. This is the corner `E²ₙ₀ = H₀(H; Hₙ(K))` of
the Cartan–Leray spectral sequence, which is all that the disk bundles of the manuscript need (the
identification `H₂(Y_d, Q_d) ≅ ℤ` or `ℤ/2` in equation `eq:relH2`, and the relative groups in the
proof of Proposition `prop:Wpmodels`).

The proof is elementary. Freeness makes the equivariant lifting problem solvable
(`SphericalRips.AttHom.exists_equivariant_lift`): a map out of a free module is defined on
representatives of the orbits of the basis and extended equivariantly. Exactness below `n` then
gives an equivariant contraction `s` of `K` in degrees below `n`
(`SphericalRips.AttHom.exists_contraction`), and `s` descends to the coinvariants. The projection
`x ↦ x - s (d x)` sends chains whose boundary dies in `K'` to cycles with the same image in `K'`,
which lifts cycles of `K'` to cycles of `K`, and identifies the kernel.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module

namespace SphericalRips.AttHom

universe u

variable {H : Type} [Group H]

/-! ### Equivariant lifting out of a free module -/

section Lift

variable {V M N : Type u} [AddCommGroup V] [AddCommGroup M] [AddCommGroup N] [Module ℤ V]
  [Module ℤ M] [Module ℤ N]
  (ρV : Representation ℤ H V) (ρM : Representation ℤ H M) (ρN : Representation ℤ H N)

/-- A permutation `σ` of the index set of a basis, compatible with an action on the module, is an
action. -/
private theorem sigma_one {ι : Type*} (b : Basis ι ℤ V) (σ : H → ι → ι)
    (hb : ∀ h i, ρV h (b i) = b (σ h i)) (i : ι) : σ 1 i = i :=
  b.injective (by rw [← hb, map_one]; rfl)

private theorem sigma_mul {ι : Type*} (b : Basis ι ℤ V) (σ : H → ι → ι)
    (hb : ∀ h i, ρV h (b i) = b (σ h i)) (g h : H) (i : ι) : σ (g * h) i = σ g (σ h i) :=
  b.injective (by rw [← hb, ← hb, ← hb, map_mul, mul_apply_eq_comp])

/-- The action on the index set of a basis induced by a compatible permutation. -/
@[implicit_reducible]
private def sigmaAction {ι : Type*} (b : Basis ι ℤ V) (σ : H → ι → ι)
    (hb : ∀ h i, ρV h (b i) = b (σ h i)) : MulAction H ι where
  smul := σ
  one_smul := sigma_one ρV b σ hb
  mul_smul := sigma_mul ρV b σ hb

/-- **Equivariant lifting out of a free module.** Let `V` have a basis permuted freely by `H`, let
`d : M → N` and `φ : V → N` be equivariant, and suppose every value of `φ` lies in the image of
`d`. Then `φ = d ∘ ψ` for an equivariant `ψ : V → M`. -/
theorem exists_equivariant_lift {ι : Type*} (b : Basis ι ℤ V) (σ : H → ι → ι)
    (hb : ∀ h i, ρV h (b i) = b (σ h i)) (hfree : ∀ h i, σ h i = i → h = 1)
    (d : M →ₗ[ℤ] N) (hd : ∀ h, d ∘ₗ ρM h = ρN h ∘ₗ d) (φ : V →ₗ[ℤ] N)
    (hφ : ∀ h, φ ∘ₗ ρV h = ρN h ∘ₗ φ) (hrange : ∀ v, φ v ∈ LinearMap.range d) :
    ∃ ψ : V →ₗ[ℤ] M, (∀ h, ψ ∘ₗ ρV h = ρM h ∘ₗ ψ) ∧ d ∘ₗ ψ = φ := by
  let _ : MulAction H ι := sigmaAction ρV b σ hb
  have hsmul (h : H) (i : ι) : h • i = σ h i := rfl
  -- a representative of each orbit, and the element moving it to a given index
  let rep : ι → ι := fun i ↦ (Quotient.mk (MulAction.orbitRel H ι) i).out
  have hrep (i : ι) : ∃ h : H, h • rep i = i := by
    have : rep i ∈ MulAction.orbit H i := (MulAction.orbitRel_apply).1
      (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel H ι) i)))
    obtain ⟨g, hg⟩ := this
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  let hsel : ι → H := fun i ↦ (hrep i).choose
  have hsel_spec (i : ι) : hsel i • rep i = i := (hrep i).choose_spec
  have hrep_smul (g : H) (i : ι) : rep (g • i) = rep i := by
    change (Quotient.mk (MulAction.orbitRel H ι) (g • i)).out =
      (Quotient.mk (MulAction.orbitRel H ι) i).out
    congr 1
    exact Quotient.sound ((MulAction.orbitRel_apply).2 ⟨g, rfl⟩)
  have hcancel (a c : H) (i : ι) (h : a • i = c • i) : a = c := by
    have : σ (c⁻¹ * a) i = i := by
      rw [← hsmul, mul_smul, h, inv_smul_smul]
    exact (inv_mul_eq_one.1 (hfree _ _ this)).symm
  have hsel_smul (g : H) (i : ι) : hsel (g • i) = g * hsel i := by
    apply hcancel _ _ (rep i)
    rw [← hrep_smul g i, hsel_spec, hrep_smul g i, mul_smul, hsel_spec]
  -- lifts of the values on representatives
  let y : ι → M := fun i ↦ (hrange (b i)).choose
  have hy (i : ι) : d (y i) = φ (b i) := (hrange (b i)).choose_spec
  let ψ : V →ₗ[ℤ] M := b.constr ℕ fun i ↦ ρM (hsel i) (y (rep i))
  have hψ (i : ι) : ψ (b i) = ρM (hsel i) (y (rep i)) := b.constr_basis ℕ _ i
  refine ⟨ψ, fun g ↦ b.ext fun i ↦ ?_, b.ext fun i ↦ ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [hb, hψ, hψ, ← hsmul, hrep_smul, hsel_smul, map_mul, mul_apply_eq_comp]
  · simp only [LinearMap.comp_apply]
    rw [hψ]
    have := congrArg (fun f ↦ f (y (rep i))) (hd (hsel i))
    simp only [LinearMap.comp_apply] at this
    rw [this, hy]
    have := congrArg (fun f ↦ f (b (rep i))) (hφ (hsel i))
    simp only [LinearMap.comp_apply] at this
    rw [← this, hb, ← hsmul, hsel_spec]

end Lift

/-! ### Chain complexes with an action -/

/-- An action of a group `H` on a chain complex of abelian groups by chain maps. -/
structure ChainAction (H : Type) [Group H] (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) where
  /-- The chain map of an element. -/
  act : H → (K ⟶ K)
  act_one : act 1 = 𝟙 K
  act_mul : ∀ g h, act (g * h) = act h ≫ act g

variable {K K' : ChainComplex (ModuleCat.{0} ℤ) ℕ}

namespace ChainAction

variable (A : ChainAction H K)

/-- The representation of `H` on the chains of degree `j`. -/
def rep (j : ℕ) : Representation ℤ H (K.X j) where
  toFun h := (A.act h).f j |>.hom
  map_one' := by rw [A.act_one]; rfl
  map_mul' g h := by rw [A.act_mul]; rfl

@[simp]
theorem rep_apply (j : ℕ) (h : H) (x : K.X j) : A.rep j h x = (A.act h).f j x := rfl

/-- The action is free in degree `j`: the chains have a basis permuted freely by `H`. -/
def FreeAt (j : ℕ) : Prop :=
  ∃ (ι : Type) (b : Basis ι ℤ (K.X j)) (σ : H → ι → ι),
    (∀ h i, (A.act h).f j (b i) = b (σ h i)) ∧ ∀ h i, σ h i = i → h = 1

theorem d_rep (i j : ℕ) (h : H) :
    (K.d i j).hom ∘ₗ A.rep i h = A.rep j h ∘ₗ (K.d i j).hom := by
  ext x
  exact congrArg (fun f : K.X i ⟶ K.X j ↦ f.hom x) ((A.act h).comm i j)

end ChainAction

/-- An equivariant contraction of `K` in the degrees below `n`: `d s₀ = 1` in degree `0` and
`d sₘ₊₁ + sₘ d = 1` in degree `m + 1`. -/
structure Contraction (A : ChainAction H K) (n : ℕ) where
  /-- The contracting maps. -/
  s : (j : ℕ) → K.X j →ₗ[ℤ] K.X (j + 1)
  equivariant : ∀ j h, s j ∘ₗ A.rep j h = A.rep (j + 1) h ∘ₗ s j
  zero : 0 < n → ∀ x, K.d 1 0 (s 0 x) = x
  succ : ∀ m, m + 1 < n → ∀ x, K.d (m + 2) (m + 1) (s (m + 1) x) + s m (K.d (m + 1) m x) = x

/-- In degree `j`, the homology vanishes exactly when every element killed by the outgoing
differential is a boundary. Degree zero. -/
theorem exists_d_eq_of_isZero_zero (hK : IsZero (K.homology 0)) (x : K.X 0) :
    ∃ y, K.d 1 0 y = x := by
  have h := (K.exactAt_iff_range_eq_ker (i := 1) (k := 0) (by simp) (by simp)).1
    ((K.exactAt_iff_isZero_homology 0).2 hK)
  have hx : x ∈ LinearMap.ker (K.d 0 0).hom := by simp
  rw [← h] at hx
  exact hx

/-- Positive degrees. -/
theorem exists_d_eq_of_isZero_succ {m : ℕ} (hK : IsZero (K.homology (m + 1))) (x : K.X (m + 1))
    (hx : K.d (m + 1) m x = 0) : ∃ y, K.d (m + 2) (m + 1) y = x := by
  have h := (K.exactAt_iff_range_eq_ker (i := m + 2) (k := m) (by simp) (by simp)).1
    ((K.exactAt_iff_isZero_homology _).2 hK)
  have hx' : x ∈ LinearMap.ker (K.d (m + 1) m).hom := hx
  rw [← h] at hx'
  exact hx'

/-! ### Coinvariants -/

/-- A chain map onto the coinvariants of an action: surjective in every degree, invariant, and with
kernel spanned by the differences `h x - x`. -/
structure IsCoinvariants (A : ChainAction H K) (q : K ⟶ K') : Prop where
  surjective : ∀ j, Function.Surjective (q.f j)
  comp_act : ∀ h, A.act h ≫ q = q
  ker_le : ∀ j x, q.f j x = 0 →
    x ∈ Submodule.span ℤ (Set.range fun p : H × K.X j ↦ (A.act p.1).f j p.2 - p.2)

namespace IsCoinvariants

variable {A : ChainAction H K} {q : K ⟶ K'} (hq : IsCoinvariants A q)
include hq

theorem q_act (j : ℕ) (h : H) (x : K.X j) : q.f j ((A.act h).f j x) = q.f j x := by
  have := congrArg (fun f : K ⟶ K' ↦ f.f j x) (hq.comp_act h)
  simpa using this

/-- An equivariant map of the chains sends the kernel of `q` into the kernel of `q`. -/
theorem q_map_eq_zero {i j : ℕ} (s : K.X i →ₗ[ℤ] K.X j)
    (hs : ∀ h, s ∘ₗ A.rep i h = A.rep j h ∘ₗ s) {x : K.X i} (hx : q.f i x = 0) :
    q.f j (s x) = 0 := by
  have hmem := hq.ker_le i x hx
  clear hx
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨h, z⟩, rfl⟩ := hy
    have := congrArg (fun f ↦ f z) (hs h)
    simp only [LinearMap.comp_apply, ChainAction.rep_apply] at this
    rw [map_sub, this, map_sub, hq.q_act, sub_self]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | smul a y _ hy => rw [s.map_smul, (q.f j).hom.map_smul, hy, smul_zero]

end IsCoinvariants

/-! ### The projection onto cycles -/

section Projection

variable {A : ChainAction H K} {n : ℕ} (c : Contraction A n)

/-- The projection `x ↦ x - s (d x)` of the chains of degree `j ≤ n`, with `s = 0` in degree `0`. -/
def proj : (j : ℕ) → K.X j →ₗ[ℤ] K.X j
  | 0 => LinearMap.id
  | m + 1 => LinearMap.id - c.s m ∘ₗ (K.d (m + 1) m).hom

theorem proj_equivariant (j : ℕ) (h : H) : proj c j ∘ₗ A.rep j h = A.rep j h ∘ₗ proj c j := by
  match j with
  | 0 => rfl
  | m + 1 =>
    simp only [proj, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
      LinearMap.comp_id, LinearMap.comp_assoc, A.d_rep]
    rw [← LinearMap.comp_assoc, c.equivariant, LinearMap.comp_assoc]

/-- The projection lands in the cycles. -/
theorem d_proj {j : ℕ} (hj : j ≤ n) (x : K.X j) (l : ℕ) : K.d j l (proj c j x) = 0 := by
  match j with
  | 0 => rw [K.shape 0 l (by simp)]; rfl
  | m + 1 =>
    by_cases hl : l = m
    · subst hl
      simp only [proj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
      rcases l with _ | m
      · rw [c.zero (by omega)]; exact sub_self _
      · have := c.succ m (by omega) (K.d (m + 2) (m + 1) x)
        rw [HomologicalComplex.d_comp_d_apply, map_zero, add_zero] at this
        rw [this, sub_self]
    · rw [K.shape (m + 1) l (by simp; omega)]; rfl

/-- The projection fixes the cycles. -/
theorem proj_of_d_eq_zero {j : ℕ} (x : K.X j) (hx : ∀ l, K.d j l x = 0) : proj c j x = x := by
  match j with
  | 0 => rfl
  | m + 1 => simp [proj, hx m]

/-- The projection does not change the image in the coinvariants of a chain whose boundary dies
there. -/
theorem q_proj {q : K ⟶ K'} (hq : IsCoinvariants A q) {j : ℕ} (x : K.X j)
    (hx : ∀ l, q.f l (K.d j l x) = 0) : q.f j (proj c j x) = q.f j x := by
  match j with
  | 0 => rfl
  | m + 1 =>
    simp only [proj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    rw [hq.q_map_eq_zero (c.s m) (c.equivariant m) (hx m), sub_zero]

/-- The projection, as a map to the kernel of the outgoing differential. -/
def projKer {j : ℕ} (hj : j ≤ n) (l : ℕ) :=
  (proj c j).codRestrict (LinearMap.ker (K.d j l).hom) fun x ↦ d_proj c hj x l

end Projection

/-- **An equivariant contraction below the first nonvanishing homology.** If the action is free
and `Hⱼ(K) = 0` for `j < n`, then `K` has an equivariant contraction in the degrees below `n`. -/
theorem exists_contraction (A : ChainAction H K) (hfree : ∀ j, A.FreeAt j) :
    ∀ n, (∀ j < n, IsZero (K.homology j)) → Nonempty (Contraction A n)
  | 0, _ => ⟨⟨fun _ ↦ 0, fun _ _ ↦ by ext; simp, fun h ↦ absurd h (lt_irrefl 0),
      fun _ h ↦ absurd h (by omega)⟩⟩
  | n + 1, hK => by
    obtain ⟨c⟩ := exists_contraction A hfree n fun j hj ↦ hK j (by omega)
    obtain ⟨ι, b, σ, hb, hσ⟩ := hfree n
    -- the new contracting map in degree `n` lifts `1 - s d` through the differential
    have hrange : ∀ v, proj c n v ∈ LinearMap.range (K.d (n + 1) n).hom := by
      intro v
      rcases n with _ | m
      · exact exists_d_eq_of_isZero_zero (hK 0 (by omega)) _
      · exact exists_d_eq_of_isZero_succ (hK (m + 1) (by omega)) _ (d_proj c le_rfl v m)
    obtain ⟨ψ, hψeq, hψd⟩ := exists_equivariant_lift (ρV := A.rep n) (ρM := A.rep (n + 1))
      (ρN := A.rep n) b σ hb hσ (d := (K.d (n + 1) n).hom) (A.d_rep _ _) (φ := proj c n)
      (proj_equivariant c n) hrange
    refine ⟨⟨Function.update c.s n ψ, fun j h ↦ ?_, fun hn x ↦ ?_, fun m hm x ↦ ?_⟩⟩
    · by_cases hj : j = n
      · subst hj; simpa using hψeq h
      · simpa [Function.update_of_ne hj] using c.equivariant j h
    · rcases n with _ | n
      · have := congrArg (fun f ↦ f x) hψd
        simpa [proj] using this
      · rw [Function.update_of_ne (by omega)]
        exact c.zero (by omega) x
    · by_cases hmn : m + 1 = n
      · subst hmn
        have := congrArg (fun f ↦ f x) hψd
        simp only [LinearMap.comp_apply, proj, LinearMap.sub_apply, LinearMap.id_apply] at this
        rw [Function.update_self, Function.update_of_ne (by omega), this, sub_add_cancel]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact c.succ m (by omega) x


/-! ### The corner -/

section Corner

variable {A : ChainAction H K} {q : K ⟶ K'} (hq : IsCoinvariants A q) (hfree : ∀ j, A.FreeAt j)
  {n : ℕ} (hK : ∀ j < n, IsZero (K.homology j))
include hq hfree hK

/-- Every cycle of the coinvariants in degree `j ≤ n` is the image of a cycle. -/
theorem exists_cycle_lift {j : ℕ} (hj : j ≤ n) (z' : K'.X j) (hz' : ∀ l, K'.d j l z' = 0) :
    ∃ w : K.X j, (∀ l, K.d j l w = 0) ∧ q.f j w = z' := by
  obtain ⟨c⟩ := exists_contraction A hfree n hK
  obtain ⟨z, rfl⟩ := hq.surjective j z'
  refine ⟨proj c j z, d_proj c hj z, q_proj c hq z fun l ↦ ?_⟩
  rw [← HomologicalComplex.Hom.comm_apply, hz']

/-- **The coinvariants have no homology below `n`.** -/
theorem isZero_homology_of_corner {j : ℕ} (hj : j < n) : IsZero (K'.homology j) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    K'.exactAt_iff_range_eq_ker (i := j + 1) (k := (ComplexShape.down ℕ).next j) (by simp) rfl]
  refine le_antisymm (K'.range_d_le_ker_d j _ _) fun z' hz' ↦ ?_
  obtain ⟨w, hw, rfl⟩ := exists_cycle_lift hq hfree hK hj.le z'
    (K'.d_apply_eq_zero_of_d_next_apply_eq_zero rfl hz')
  have hex : ∃ v, K.d (j + 1) j v = w := by
    rcases j with _ | m
    · exact exists_d_eq_of_isZero_zero (hK 0 hj) w
    · exact exists_d_eq_of_isZero_succ (hK _ hj) w (hw m)
  obtain ⟨v, rfl⟩ := hex
  exact ⟨q.f _ v, HomologicalComplex.Hom.comm_apply q _ _ v⟩

/-- **The map to the homology of the coinvariants is surjective in degree `n`.** -/
theorem homologyMap_surjective_of_corner :
    Function.Surjective (HomologicalComplex.homologyMap q n) := by
  intro y
  obtain ⟨⟨z', hz'⟩, rfl⟩ := K'.moduleCatKerHomologyClass_surjective rfl y
  obtain ⟨w, hw, hwq⟩ := exists_cycle_lift hq hfree hK le_rfl z'
    (K'.d_apply_eq_zero_of_d_next_apply_eq_zero rfl hz')
  refine ⟨K.moduleCatKerHomologyClass rfl ⟨w, hw _⟩, ?_⟩
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
  congr 1
  exact Subtype.ext hwq

/-- **The kernel of the map to the homology of the coinvariants is spanned by the differences
`h_* x - x`** in degree `n`. -/
theorem mem_span_of_homologyMap_eq_zero (x : K.homology n)
    (hx : HomologicalComplex.homologyMap q n x = 0) :
    x ∈ Submodule.span ℤ (Set.range fun p : H × K.homology n ↦
      HomologicalComplex.homologyMap (A.act p.1) n p.2 - p.2) := by
  obtain ⟨c⟩ := exists_contraction A hfree n hK
  obtain ⟨⟨z, hz⟩, rfl⟩ := K.moduleCatKerHomologyClass_surjective rfl x
  rw [HomologicalComplex.homologyMap_moduleCatKerHomologyClass] at hx
  obtain ⟨⟨_, b', rfl⟩, hb'⟩ := (K'.exact_inclusion_moduleCatKerHomologyClass rfl
    (p := n + 1) (by simp) _).1 hx
  obtain ⟨b, rfl⟩ := hq.surjective _ b'
  have hb : q.f n (z - K.d (n + 1) n b) = 0 := by
    rw [map_sub, ← HomologicalComplex.Hom.comm_apply]
    exact sub_eq_zero.2 (congrArg Subtype.val hb').symm
  -- the class of `z` is the class of the cycle `u = z - d b`, a combination of differences
  set cl := K.moduleCatKerHomologyClass (n := n) rfl
  have hcl : cl ⟨z, hz⟩ = cl (projKer c le_rfl _ (z - K.d (n + 1) n b)) := by
    have : projKer c le_rfl _ (z - K.d (n + 1) n b) = ⟨z, hz⟩ - ⟨K.d (n + 1) n b,
        K.range_d_le_ker_d n _ _ (LinearMap.mem_range_self _ b)⟩ := by
      apply Subtype.ext
      simp only [projKer, Submodule.coe_sub]
      refine proj_of_d_eq_zero c _ fun l ↦ ?_
      rw [map_sub, K.d_apply_eq_zero_of_d_next_apply_eq_zero rfl hz l,
        HomologicalComplex.d_comp_d_apply, sub_zero]
    rw [this, map_sub, eq_comm, sub_eq_self]
    exact (K.exact_inclusion_moduleCatKerHomologyClass rfl (p := n + 1) (by simp) _).2
      ⟨⟨_, b, rfl⟩, rfl⟩
  rw [hcl]
  let Φ : K.X n →ₗ[ℤ] K.homology n := cl ∘ₗ projKer c le_rfl _
  change Φ (z - K.d (n + 1) n b) ∈ _
  have hmem := hq.ker_le n _ hb
  generalize z - K.d (n + 1) n b = u at hmem
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨h, v⟩, rfl⟩ := hy
    refine Submodule.subset_span ⟨(h, Φ v), ?_⟩
    simp only [map_sub, Φ, LinearMap.comp_apply, cl,
      HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
    congr 2
    apply Subtype.ext
    have := congrArg (fun f ↦ f v) (proj_equivariant c n h)
    exact this.symm
  | zero => simp
  | add y w _ _ hy hw => rw [map_add]; exact Submodule.add_mem _ hy hw
  | smul a y _ hy => rw [Φ.map_smul]; exact Submodule.smul_mem _ _ hy

end Corner

end SphericalRips.AttHom
