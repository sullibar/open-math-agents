import Mathlib

/-!
# Federer's question on the mass of a product of multivectors in orthogonal subspaces

Source: https://mathoverflow.net/questions/364707 (July 2020; no answers, 3 comments)
Credit: @sullibar

## The question, as the source states it
The source quotes two passages of Federer's "Geometric measure theory" (1969) and asks whether
these matters are understood by now. In 1.8.3: very little is known about the unit ball of the
comass norm; what are its extreme points? In 1.8.4: "Suppose S and T are mutually orthogonal
subspaces of an inner product space V, s : S → V and t : T → V are the inclusion maps,
ξ ∈ im ∧_p s and η ∈ im ∧_q t. The equation ‖ξ ∧ η‖ = ‖ξ‖ · ‖η‖ holds if either ξ or η is
simple. [...] I do not know whether the above equation holds in case neither ξ nor η is
simple." Here, for a finite-dimensional real inner product space V, the comass of φ ∈ ∧^m V* is
‖φ‖ = sup {φ(ξ) : ξ ∈ ∧_m V decomposable with |ξ| ≤ 1} (|·| the Euclidean norm of ∧_m V), and
the mass of ξ ∈ ∧_m V is ‖ξ‖ = sup {φ(ξ) : φ ∈ ∧^m V* with ‖φ‖ ≤ 1}.

## What this file states
The equation of 1.8.4 for the mass: for orthogonal subspaces S, T of a finite-dimensional real
inner product space V, every p-vector ξ of S and every q-vector η of T satisfy
‖ξ ∧ η‖ = ‖ξ‖ ‖η‖, where ‖·‖ is the mass and ξ, η are viewed in the exterior algebra of V.
So the answer stated is yes; a disproof (a pair ξ, η with ‖ξ ∧ η‖ < ‖ξ‖ ‖η‖) answers the
question just as well. The question of 1.8.3 (describe the extreme points) is not a statement
that can be proved or disproved and is not stated.

Why this is not settled. The inequality ‖ξ ∧ η‖ ≤ ‖ξ‖ ‖η‖ always holds, and Federer proved
equality when ξ or η is simple. The same equation for the comass of forms α, β on orthogonal
subspaces, where ‖α ∧ β‖ ≥ ‖α‖ ‖β‖ always holds, was proved by F. Morgan (Linear Algebra
Appl. 66 (1985)) in low degrees and codegrees and was disproved in general by R. Züst
(arXiv:2503.12402, 2025, to appear in Crelle): there is Φ ∈ ∧^8 ℝ^16 of comass 1 whose two
copies Φ₁, Φ₂ on the orthogonal factors of ℝ^32 = ℝ^16 ⊕ ℝ^16 satisfy ‖Φ₁ ∧ Φ₂‖ ≥ 294/256.
Züst's abstract calls this a negative answer to a question posed by Federer, and his
introduction notes that Federer's question is, strictly speaking, about the mass. What is
stated here is that literal question, for the mass. The mass equation follows from the comass
equation in the same degrees and dimensions (so it holds in Morgan's cases), but the converse
is not clear: ‖ξ ∧ η‖ = ‖ξ‖ ‖η‖ only needs some form γ of comass at most 1 with
γ(ξ ∧ η) = ‖ξ‖ ‖η‖, and γ need not be a product α ∧ β. Züst's bound comes from evaluating
Φ₁ ∧ Φ₂ on a 16-plane that is not of the form ξ ∧ η. So the counterexample for the comass does
not decide the mass equation, and I found no proof or disproof of it.
Morgan's paper (read in full) states the question of 1.8.4 as the comass equality, calls it
open since Federer, and proves it in his cases (Theorem 5.1); he deduces that the product of
two mass-minimizing normal currents is mass-minimizing in those cases (Theorem 5.2) and says
that this "remains open in higher dimensions". He treats the comass equality as sufficient
for the product question, and says nothing more about the mass.
The question is equivalent to Federer's 4.1.8 (is ‖S × T‖ = ‖S‖ × ‖T‖ for currents). After
Züst's paper, Z. Liu (arXiv:2508.21045v6, June 2026, Section 2.3) states the corresponding
equality of mass norms of real homology classes of products in Morgan's cases and writes that
it is an open problem whether it holds in all dimensions and codimensions, citing Züst for
recent progress; Y. Zhang (arXiv:2512.04789, Remark 6.8) says that whether a product of
minimizers is minimizing is still largely open.

## Modelling choices
* V is a finite-dimensional real inner product space (the source's setting); taking V in
  `Type` loses nothing, since V is isometric to a Euclidean space ℝ^n. m-vectors of V
  are elements of the exterior algebra of V; m-covectors are alternating m-linear forms
  `V [⋀^Fin m]→ₗ[ℝ] ℝ`, and φ(v₁ ∧ ⋯ ∧ v_m) = φ(v₁, …, v_m), which is Federer's pairing.
* `comass m φ` is the supremum of |φ(v₁, …, v_m)| over orthonormal v₁, …, v_m. A decomposable
  ξ ≠ 0 is |ξ| times v₁ ∧ ⋯ ∧ v_m for an orthonormal family, so this is the supremum of the
  source over decomposable ξ with |ξ| ≤ 1. The absolute value changes nothing for m ≥ 1 and
  gives |φ| for m = 0. For m > dim V there is no such family, φ = 0, and the value is 0.
* `pairing m φ` extends φ linearly to the whole exterior algebra, being 0 on the components of
  degree other than m. `mass m ξ` is the supremum of φ(ξ) over φ with `comass m φ ≤ 1`: the
  mass of the component of degree m of ξ.
* ξ is a p-vector of S, that is, an element of `⋀[ℝ]^p S`, pushed to V by the inclusion
  (Federer's ξ ∈ im ∧_p s), and likewise η; ξ ∧ η is their product in the exterior algebra of
  V, of degree p + q. S and T need not span V.
* Both sets are bounded above (checked in `sanity-checks.lean`), so `sSup` is a true supremum.
  The set for the mass always contains 0. The set for the comass is empty exactly when
  m > dim V, where `sSup ∅ = 0` is the right value since φ = 0.
-/

namespace OMA.S_mo_364707

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The comass of an `m`-covector `φ`: the supremum of `|φ(v₁, …, v_m)|` over orthonormal
`v₁, …, v_m`. -/
noncomputable def comass (m : ℕ) (φ : V [⋀^Fin m]→ₗ[ℝ] ℝ) : ℝ :=
  sSup {x | ∃ v : Fin m → V, Orthonormal ℝ v ∧ x = |φ v|}

/-- The pairing of an `m`-covector with the exterior algebra: `φ(v₁ ∧ ⋯ ∧ v_m) = φ(v₁, …, v_m)`,
and `0` on the components of degree other than `m`. -/
noncomputable def pairing (m : ℕ) (φ : V [⋀^Fin m]→ₗ[ℝ] ℝ) : ExteriorAlgebra ℝ V →ₗ[ℝ] ℝ :=
  ExteriorAlgebra.liftAlternating (Pi.single m φ)

/-- The mass of (the component of degree `m` of) `ξ`: the supremum of `φ(ξ)` over the
`m`-covectors `φ` of comass at most `1`. -/
noncomputable def mass (m : ℕ) (ξ : ExteriorAlgebra ℝ V) : ℝ :=
  sSup {x | ∃ φ : V [⋀^Fin m]→ₗ[ℝ] ℝ, comass m φ ≤ 1 ∧ x = pairing m φ ξ}

/-- MathOverflow 364707, Federer's question (Geometric measure theory, 1.8.4): if `S` and `T`
are orthogonal subspaces of a finite-dimensional real inner product space, `ξ` is a `p`-vector
of `S` and `η` is a `q`-vector of `T`, then the mass of `ξ ∧ η` is the product of the masses of
`ξ` and `η`. A disproof is an equally valid answer. -/
theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (S T : Submodule ℝ V), S ⟂ T → ∀ (p q : ℕ) (ξ : ⋀[ℝ]^p S) (η : ⋀[ℝ]^q T),
      mass (p + q) (ExteriorAlgebra.map S.subtype (ξ : ExteriorAlgebra ℝ S) *
          ExteriorAlgebra.map T.subtype (η : ExteriorAlgebra ℝ T)) =
        mass p (ExteriorAlgebra.map S.subtype (ξ : ExteriorAlgebra ℝ S)) *
          mass q (ExteriorAlgebra.map T.subtype (η : ExteriorAlgebra ℝ T)) := by
  sorry

end OMA.S_mo_364707
