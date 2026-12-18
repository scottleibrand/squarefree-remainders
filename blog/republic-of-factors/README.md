# From the Republic of Factors to Erdős problem 11

After seeing claims from people interpreting recent major AI math advances that the primes are somehow more fundamental than the integers, I decided to explore what it would mean to represent numbers using what I call base-prime notation, and what mathematicians call [prime factorization](https://math.libretexts.org/Bookshelves/Combinatorics_and_Discrete_Mathematics/A_Spiral_Workbook_for_Discrete_Mathematics_%28Kwong%29/05%3A_Basic_Number_Theory/5.06%3A_Fundamental_Theorem_of_Arithmetic). This representation makes multiplication and exact division trivial (and even factoring, because the numeric representation is just a list of the number’s prime factors). In exchange, simple addition and subtraction (including counting) and conversion of large numbers back and forth to base 10 or binary can become much more difficult.

To help me really internalize how that would all work, I had GPT-6.3 Astra write me a tutorial in the form of an alternate history of an imaginary civilization it called the Republic of Factors, where math is developed by merchants more concerned with subdividing and recombining shipments than with counting and adding sums. In our world, you can see the appeal of easy subdivision in the dozen, the gross, the 24-hour day, and the 60 seconds to a minute and 60 minutes to an hour. Extending that story to learn how various mathematical discoveries would've been made by folks using such a notation was a fun way to learn an otherwise esoteric topic, and explore the ways in which the algorithms required would differ from ours.

After getting to the point where the alternate history switched from plausible to more just-so stories, I switched to straightforwardly applying “base-prime” math to real-world problems, up to and including a Diffie-Hellman key exchange. Then, I asked Codex to go off and start looking for real-world problems that could be solved with the algorithms we'd developed. It settled on a famous conjecture, [Erdős #11](https://www.erdosproblems.com/11). Can you start with any odd integer greater than 1 and subtract 2, 4, 8, 16, … to get a positive squarefree number? That is a genuine open mathematical problem using the tension between two representations of the same numbers, and it had open work we could tackle. [OEIS A377587](https://oeis.org/A377587) records the smallest odd integer greater than 1 that defeats the first *n* attempts. Our base-prime arithmetic proved useful to Codex in developing an efficient sieving algorithm to extend that computation beyond 2 × 10¹⁸. Codex also proved parts of the argument in Lean.

## The Spare Button

*A merchant can take a square root at sight. To add one button to an order she may have to send for help.*

In the story, the “I” belongs to the Republic’s fictional historian. The examination papers and disputes are invented. You can check the arithmetic.

Our narrator uses ordinary numerals to translate the merchants’ conversations. On a packing slip, though, each column counts copies of a prime. Read from the right, starting with twos, then threes, then fives. So the factor list [2, 2, 2, 2, 3, 3] fits into two columns. The merchants write `24`.

1. **[The packing slips](01-packing-slips.md)** — Why give a senior clerk a single button to put away?

2. **[The boxmakers](02-boxmakers.md)** — Nell would like to buy her uncle’s business. How much is a customer worth if he makes boxes that hold ninety-seven bottles?

3. **[The price list](03-price-list.md)** — A woman with a trunk full of buttons and a printer with three scraps of paper go into business. The musicians reopen an old dispute.

4. **[Two columns on the manifest](04-manifest.md)** — How much of a sum can you know before you add it up? The question goes to a vote.

[The historian’s shelf](notes.md) collects the mathematical explanations and sources. You can also [download the illustrated EPUB](The-Spare-Button.epub).

If you’d like to see where this led in our world, keep reading.

## What comes after a gross?

Suppose I have a gross of something. In the Republic I can write the quantity as

**[2, 2, 2, 2, 3, 3]**

Can I split the shipment evenly among a dozen merchants? Sure. Cross off [2, 2, 3] and see what's left. Each gets [2, 2, 3], another dozen. I didn't have to know that a gross is 144.

Now suppose somebody finds one more in the bottom of the boat.

**[5, 29]**

Where'd the 5 and the 29 come from? If you're like me, you multiplied out the first list, added one, and factored 145. In other words, you left the Republic to do the arithmetic and came back with the answer.

There's a bit of cheating going on even in the way I wrote the answer. I wrote the tenth prime, 29, **in decimal**. The merchants can just put a stroke in the tenth column. The merchants can just put a stroke in the tenth column. The merchants can just put a stroke in the tenth column. If you already know that symbol means 29, converting [5, 29] back to decimal is just multiplication. What if all you know is that it's the tenth prime? Where do you get the translation table in the first place?

And it's no accident that every factor changed. If a prime divided both 144 and 145, it would divide their difference, 1. Every time you count up by one, you have to replace the entire list.

## A question a merchant could answer at a glance

A number is squarefree if no prime occurs twice in its list. A gross flunks that test spectacularly. A gross plus one passes.

So Erdős is asking us to do something that's awkward in the Republic, subtraction, and then something that's almost embarrassingly easy, checking for duplicates. Try it with 533. Start over at 533 each time.

| Subtract | Remainder | What the merchant sees |
| ---: | ---: | --- |
| 2 | 531 | [**3, 3**, 59] |
| 4 | 529 | [**23, 23**] |
| 8 | 525 | [3, **5, 5**, 7] |
| 16 | 517 | [11, 47] |

It takes four tries. What makes 533 interesting is that it's the *first* odd integer greater than 1 that takes that many. That's why a(3) is 533.

What would a counterexample to Erdős look like in the sequence? Eventually you'd get stuck. Once you reached the first odd number that never works, allowing more powers of two would never move you past it.

## How to look for a number that keeps failing

Look again at the first row. To know that subtracting 2 won't work, we didn't need the 59. We just needed the two 3s. And now we know something about a whole lot of other numbers. **Every number that's 2 more than a multiple of 9 will fail that same test.**

The third row gives us another condition. We want numbers that are 8 more than a multiple of 25. Once we've found 533, we can add 9 × 25 = 225 as many times as we like and keep both failures. To stay odd, take every other step. Try 983. Subtract 2 and you get 981, or 9 × 109. Subtract 8 and you get 975, or 25 × 39.

If you've read [the story of Bess’s counters](04-manifest.md#bess), imagine fitting one wheel with 9 positions and another with 25. At 533 they read 2 and 8. At 983 they read 2 and 8 again. Bess wanted to know how many buttons had come through the gate. We want to know when the wheels will show those two readings together, however many buttons go through.

If you've read [the story of Bess’s counters](04-manifest.md#bess), imagine fitting one wheel with 9 positions and another with 25. At 533 they read 2 and 8. At 983 they read 2 and 8 again. Bess wanted to know how many buttons had come through the gate. We want to know when the wheels will show those two readings together, however many buttons go through.

That's a small example of how to turn the search around. Pick repeated factors and see which numbers they rule out for particular exponents. The [search algorithm](../../METHODS.md) combines conditions like these for small primes. For large primes, multiples of their squares are far apart, so the program looks for pairs of multiples spaced exactly the right distance apart to be remainders of the same number.

[James Kerr](https://github.com/QuantQJ/palomar-oeis-a377587) had computed a(13). We computed the next two terms.

| Term | First odd integer to fail all *n* tests | First power that works |
| --- | ---: | ---: |
| a(14) | 218,243,035,014,578,023 | 2¹⁵ = 32,768 |
| a(15) | 2,196,376,850,869,726,373 | 2¹⁶ = 65,536 |

Between those two numbers are 989,066,907,927,574,174 odd integers. We already had a way to find numbers that might fail the first 14 tests. Why build a bigger search for 15 when we could just try subtracting 32,768 from whichever ones made it through 14?

In [80 runs](../../A15/README.md) the sieve left 3,223 distinct candidates to check. Only six of those actually needed that fifteenth test. All six passed.

That means every odd integer greater than 1 below a(15) works with one of the first 15 positive powers of two. And a(15) itself works with the sixteenth. So we've checked the conjecture through **2,196,376,850,869,726,373**.

## What did we prove?

Checking that 533 fails three times took three rows of a table. How do you check that I didn't miss an earlier example? That's where almost all the work went for the two new terms.

Codex generated the programs, the formal proofs and the [paper](../../paper/main.pdf) under my direction. Lean 4 checked the arithmetic for the examples and the deductions that establish they're the first **assuming the searches covered every possible earlier failure**. The C++ programs that did those searches ran outside Lean. We included the [code, logs and checks](https://doi.org/10.5281/zenodo.25386889) so somebody else can try to find something we missed.

The general conjecture is still open. One thing I like about where this ended up is that we got to throw away most of the merchants' bookkeeping. In the first row of that table, all we ever wanted to know was whether we could cross out a pair of 3s.
