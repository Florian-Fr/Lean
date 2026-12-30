module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# One summand along a zigzag

A line summand at a vertex consists of a vector and a functional taking value one
there, or the zero summand. A pair of nested subspaces `K < L` at the first vertex
specifies that the vector lies in `L` and the functional vanishes on `K`. For each
orientation, these conditions can be propagated down the path by images or preimages.
If the inclusion ceases to be strict, the line can end at the current vertex.
-/

@[expose] public section

noncomputable section

namespace TopComb.BoundaryZigzag

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A split copy of `k` or the zero summand at one index. -/
structure Line (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  /-- Whether the bar is present. -/
  live : Prop
  /-- The generator of the summand. -/
  vec : V
  /-- Its coordinate. -/
  coord : Module.Dual k V
  pair : live → coord vec = 1
  vec_zero : ¬live → vec = 0
  coord_zero : ¬live → coord = 0

namespace Line

instance : Zero (Line k V) where
  zero := ⟨False, 0, 0, False.elim, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A line with the indicated generator and coordinate. -/
def ofPair (v : V) (φ : Module.Dual k V) (h : φ v = 1) : Line k V :=
  ⟨True, v, φ, fun _ ↦ h, fun h ↦ (h trivial).elim, fun h ↦ (h trivial).elim⟩

/-- Compatibility with a structure map, including arrows crossing an endpoint. -/
def Along (f : V →ₗ[k] W) (x : Line k V) (y : Line k W) : Prop :=
  (x.live → f x.vec = y.vec) ∧ (y.live → ∀ v, y.coord (f v) = x.coord v)

/-- The endpoint conditions for two nested subspaces. -/
def Fits (K L : Submodule k V) (x : Line k V) : Prop :=
  x.live ∧ x.vec ∈ L ∧ K ≤ LinearMap.ker x.coord

theorem separate {K : Submodule k V} {x : V} (hx : x ∉ K) :
    ∃ φ : Module.Dual k V, φ x = 1 ∧ K ≤ LinearMap.ker φ := by
  have hn : K.mkQ x ≠ 0 := by
    rw [ne_eq, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hx
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hn
  refine ⟨φ.comp K.mkQ, hφ, ?_⟩
  rw [LinearMap.ker_comp]
  intro v hv
  rw [Submodule.mem_comap, show K.mkQ v = 0 from
    LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])]
  exact Submodule.zero_mem _

theorem exists_fits {K L : Submodule k V} (h : K < L) : ∃ x : Line k V, Fits K L x := by
  obtain ⟨x, hx, hn⟩ := IsConcreteLE.exists_of_lt h
  obtain ⟨φ, hφ, he⟩ := separate hn
  exact ⟨ofPair x φ hφ, trivial, hx, he⟩

/-- On an outgoing arrow, transport both spaces by direct image. If their images
agree, subtract a vector in `K` to obtain a generator in the kernel. -/
theorem forward (f : V →ₗ[k] W) (R : Line k W → Prop) (h0 : R 0)
    (hr : ∀ K L, K < L → ∃ y, R y ∧ Fits K L y)
    {K L : Submodule k V} (h : K < L) :
    ∃ x y, Fits K L x ∧ R y ∧ Along f x y := by
  rcases (Submodule.map_mono (f := f) h.le).lt_or_eq with ht | ht
  · obtain ⟨y, hy, ha, ⟨v, hv, he⟩, hk⟩ := hr _ _ ht
    have hp : y.coord (f v) = 1 := by rw [he, y.pair ha]
    refine ⟨ofPair v (y.coord.comp f) hp, y, ⟨trivial, hv, ?_⟩, hy,
      (fun _ ↦ he), (fun _ _ ↦ rfl)⟩
    exact fun w hw ↦ hk (Submodule.mem_map_of_mem hw)
  · obtain ⟨v, hv, hn⟩ := IsConcreteLE.exists_of_lt h
    obtain ⟨w, hw, he⟩ := (show f v ∈ K.map f by rw [ht]; exact Submodule.mem_map_of_mem hv)
    have hn' : v - w ∉ K := fun h' ↦ hn (by simpa using K.add_mem h' hw)
    obtain ⟨φ, hφ, hk⟩ := separate hn'
    exact ⟨ofPair (v - w) φ hφ, 0, ⟨trivial, L.sub_mem hv (h.le hw), hk⟩, h0,
      fun _ ↦ (map_sub f v w).trans (sub_eq_zero.mpr he.symm), False.elim⟩

/-- A functional annihilating the preimage of `K` extends along the map to one
annihilating `K`, by factoring through the quotient by `K`. -/
theorem extend_coord (f : W →ₗ[k] V) (K : Submodule k V) (ψ : Module.Dual k W)
    (h : K.comap f ≤ LinearMap.ker ψ) :
    ∃ φ : Module.Dual k V, K ≤ LinearMap.ker φ ∧ ∀ w, φ (f w) = ψ w := by
  have hr : ψ ∈ LinearMap.range (K.mkQ.comp f).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_comp,
      Submodule.ker_mkQ, Submodule.mem_dualAnnihilator]
    exact fun w hw ↦ h hw
  obtain ⟨φ, rfl⟩ := hr
  refine ⟨φ.comp K.mkQ, ?_, fun _ ↦ rfl⟩
  intro v hv
  change φ (K.mkQ v) = 0
  rw [show K.mkQ v = 0 from LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ]), map_zero]

/-- On an incoming arrow, transport both spaces by inverse image. If their preimages
agree, the coordinate can be chosen to vanish on the entire image of the arrow. -/
theorem backward (f : W →ₗ[k] V) (R : Line k W → Prop) (h0 : R 0)
    (hr : ∀ K L, K < L → ∃ y, R y ∧ Fits K L y)
    {K L : Submodule k V} (h : K < L) :
    ∃ x y, Fits K L x ∧ R y ∧ Along f y x := by
  rcases (Submodule.comap_mono (f := f) h.le).lt_or_eq with ht | ht
  · obtain ⟨y, hy, ha, hv, hk⟩ := hr _ _ ht
    obtain ⟨φ, he, hw⟩ := extend_coord f K y.coord hk
    have hp : φ (f y.vec) = 1 := (hw y.vec).trans (y.pair ha)
    exact ⟨ofPair (f y.vec) φ hp, y, ⟨trivial, hv, he⟩, hy, fun _ ↦ rfl, fun _ ↦ hw⟩
  · obtain ⟨v, hv, hn⟩ := IsConcreteLE.exists_of_lt h
    have hn' : v ∉ K ⊔ LinearMap.range f := by
      intro hv'
      obtain ⟨w, hw, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv'
      have hu : u ∈ K.comap f := by
        rw [ht, Submodule.mem_comap]
        simpa using L.sub_mem hv (h.le hw)
      exact hn (K.add_mem hw hu)
    obtain ⟨φ, hφ, he⟩ := separate hn'
    refine ⟨ofPair v φ hφ, 0, ⟨trivial, hv, le_trans le_sup_left he⟩, h0,
      False.elim, fun _ w ↦ ?_⟩
    exact he (Submodule.mem_sup_right (LinearMap.mem_range_self f w))

end Line

end TopComb.BoundaryZigzag
