**CO739 : Formalization in Combinatorics**

**2025-10-27 Update**: 
This is my (Richard Zhang's) repository for my work in CO739 at the University of Waterloo.
My final project for the course is located in the file `CO739/Project/Ramsey.lean` --- 
it's a (sorry-free) proof of a version of Ramsey's theorem on sequences of natural numbers.

I also have (sorry-free) solutions to several of the exercises under `CO739/Exercises/`, namely 
`WellOrder.lean`, `Zorn.lean`, `WellQuasiOrder.lean`, and `SquareSum.lean`.
The original versions of the exercises can be seen under the `main` branch of this repository.

---

This is the repository of information and exercises for CO739,
a course taking place in the Spring 2024 Term at the University of Waterloo. 

Class takes place in PHY150 from 11:30-2:20 each Friday. 
I'm Peter Nelson, and am usually found in MC5128. Knock if the door is closed. 

The `/Exercises` folder contains guided examples of proofs for students to fill in. 
It will be continually updated as the term progresses. The ones preceded with _ are 
not yet prepared as actual exercises, so are probably very hard before I write the 
guided version. However if you want to do all the work for one of those yourself 
right now, be my guest! 

**Resources**

* The [Natural Number Game!](https://adam.math.hhu.de/#/g/leanprover-community/nng4).
    The best place to dip your toe.
    A browser-based 'game' where you prove properties of the natural numbers, essentially from scratch.
    This will allow you to write lean code before you start with all the command line stuff. 
* the [Lean community website](https://leanprover-community.github.io/).
    Links to instructions for installing lean on your OS are on the left. 
* [Mathematics in Lean](https://github.com/leanprover-community/mathematics_in_lean) -
    an interactive textbook that will teach you how to interact with mathlib to prove theorems.
    Instructions for installing the interactive part are found in the readme. 
* [Theorem proving in Lean 4](https://leanprover.github.io/theorem_proving_in_lean4/) - 
    a non-interactive textbook with some more detailed information about using the language for math.
    This is closer to a reference work, but is still written in a readable style. 
* The [Lean community Zulip Chat](https://leanprover.zulipchat.com/).
    This is a message board where all the questions
    you have can be answered by the community. People there are friendly, happy to see new faces,
    know a lot more than me, and will try hard to help with questions you have.
    To get high-quality answers to your questions, make sure you ask any specific questions about lean code with a
    MWE (minimal working example), meaning something that someone could copy/paste into their own vscode window
    without errors. (Ask me for details if you're unsure about what this means.)
* The [documentation page for mathlib4](https://leanprover-community.github.io/mathlib4_docs/index.html).
    Every theorem in mathlib is here, and to a certain extent documented. I have this as an always-open tab.
* The [Github page for mathlib4](https://github.com/leanprover-community/mathlib4).
    You will need to interact with this if/when you contribute to mathlib. 
* [The Mechanics of Proof](https://hrmacbeth.github.io/math2001/) - a textbook for undergraduate students
    that teaches proofs using lean, written by Heather Macbeth from Fordham University. 
    Unlike this class, its target audience is students that don't already know how proofs work,
    so much of what it is teaching mathematically will already be very familiar to you.
    It is a very well-prepared resource though; many of you will find it useful to have a look.
* Martin Dvorak's [Lean Tactic Cheat Sheet](https://github.com/apnelson1/CO739/blob/main/lean-tactics.pdf).
* [Functional programming in Lean](https://lean-lang.org/functional_programming_in_lean/). This is an online textbook
    that teaches you how to use Lean4 as an actual programming language. I know almost nothing about this side of the
    language, but I hear that you can do things like make it say "Hello World" and sort arrays. 
* My [Lean Matroids Repo](https://github.com/apnelson1/Matroid). Here be dragons.  
* [Information about forks](https://docs.github.com/en/pull-requests/collaborating-with-pull-requests/working-with-forks/about-forks)

**Exercises** 

* [`Zorn.lean`](https://github.com/apnelson1/CO739/blob/main/CO739/Exercises/Zorn.lean):
  A formalization of Incatasciato and Sánchez Terraf's [new proof of Zorn's lemma](https://arxiv.org/pdf/2404.11638) .
    The self-contained proof of the lemma is right at the end of the paper.
  (If you read the rest of the it, you will see that the authors also formalized the proof themselves.
      But it seems liked a great exercise for us to start with, so we do it independently from scratch)

* [`WellOrder.lean`](https://github.com/apnelson1/CO739/blob/main/CO739/Exercises/WellOrder.lean):
      '_The Axiom of Choice is obviously true, the well-ordering principle obviously false,
     and who can tell about Zorn's lemma?_' - Jerry Bona.
      This exercise formalizes a derivation of 'obviously false' from 'who can tell'.
      The proof follows a sketch given in an exercise of Tao's 'Analysis 1'.
      (The sketch is reproduced in the comments in the file, so there is probably no need to refer to the book directly.)

* [`SquareSum.lean`](https://github.com/apnelson1/CO739/blob/main/CO739/Exercises/SquareSum.lean):
    A formalization of Zagier's 'one-sentence' [proof](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.2307/2323918/fulltext.pdf) that every prime `p ≡ 1 (mod 4)` is the sum of two squares; 
    The formalization is more than one sentence. 

* [`WellQuasiOrder.lean](https://github.com/apnelson1/CO739/blob/main/CO739/Exercises/WellQuasiOrder.lean)
    The definition of a well-quasi-order, and a characterization of well-quasi-orders in terms of antichains and descending sequences. 
