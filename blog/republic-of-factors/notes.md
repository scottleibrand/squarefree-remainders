*The Republic of Factors · The Spare Button · Notes and sources*

# The historian’s shelf

[Series](README.md#the-spare-button) · ← [Two columns on the manifest](04-manifest.md) · [Back to the search](README.md#how-to-look-for-a-number-that-keeps-failing)

The Republic, its documents and the priority dispute are inventions. The mathematical statements can be checked without taking a view on the honesty of the witnesses. The names used in our history are here for readers who’d like to follow an idea out of the book.

## Reading a packing slip

The rightmost column counts twos. To its left come threes, fives, sevens, elevens and so on. On a slip the mark **112** means two twos, one three and one five. The ordinary quantity is sixty. When the counts get long, the printer separates them with little fences.

One is a slip with every column blank, conventionally printed **0**. For zero articles we’ve used the word **EMPTY**. No finite assortment of multiplications by primes can take you from one to zero.

The popular name *base-prime* is a convenience of the present history. In a positional system each place has a value that you add so many copies of. Here each column names a factor and tells you how many copies to multiply in. The usual mathematical description is the prime factorization of a positive integer, recorded by its exponents.

<img src="images/account19-1.png" width="460" alt="Job, What the clerk does. Multiply, Add the entries. Divide, Subtract the entries. Take a square root, Halve each entry. Greatest common divisor, Take the smaller in each column. Least common multiple, Take the larger in each column. Count the divisors, Add one to each entry and multiply the results">

The last three rules are for positive whole numbers. Red ink extends the first two to positive fractions. With fractional strokes as well, the clerks can name the positive roots of those fractions. Plenty of lengths remain outside even that enlarged ledger.

An example is one plus the square root of two. If it had a finite slip with fractional strokes, raising it to some positive whole power would clear all the denominators and yield a rational number. Yet every time you multiply it out you get a positive whole number plus a positive whole multiple of the square root of two. You can check this by multiplying one more time. The troublesome term never disappears.

## The printers and the boxmakers

**The wheels.** The percentages in Chapter 4 come from multiplying the fractions left uncut by the individual prime cutters. Their long-run behavior is Mertens’ product theorem. Doubling the number of doublings approximately halves that fraction, once the limit is large. See Kevin Ford’s [*Anatomy of Integers and Random Permutations*](https://ford126.web.illinois.edu/lectnotes_2025.pdf).

**The boxes.** Nell’s average for a fixed directory can be made exact. For boxes up through ten, take the shipment size uniformly from one through 2,520. Every size of box divides 2,520. For two wines, pick from that same range twice, independently. Any larger finite directory can have its own common multiple. The increasingly long accounts describe what happens as the range grows. There is no need to pick a whole number uniformly from an infinite list.

If you prefer to stop the shipments at an arbitrary number, the shortfall for each box size is less than one notice in a complete run from one to that number. For a fixed list of boxes, the effect on the averages disappears as the runs grow longer. For two wines the chance that any given box works is at most the square of the reciprocal of its size. Nell’s bound on the rest of the directory therefore holds for these runs too.

**The spare pennies.** Here’s a sharper check than the one Nell used. The ninth contribution is 1/81. Increase it slightly to 1/72, a ninth of an eighth. That’s exactly the difference between 1/8 and 1/9. Increase the tenth contribution to the difference between 1/9 and 1/10. Add the two. The ninths cancel. Continue and the last tiny fraction is all that separates the enlarged tail from 1/8. The same trick starts anywhere.

**The messenger.** In a complete cycle through any finite set of prime wheels, each combination occurs once. Two positions with the same readings would have a difference divisible by every prime on the axle, hence by their product, the length of the cycle. There are as many positions as combinations. The same observation applies separately to each wine. When all primes are allowed, the fraction of pairs with no shared prime tends to six divided by the square of pi. This follows from Euler’s evaluation of the sum of reciprocal squares as the square of pi divided by six. The argument in Chapter 9 needs only the numerical estimate.

**A check on 1.645.** Add the reciprocal squares through ten thousand. You get about 1.644834. The next entries together add less than 0.0001 by the sharper check above. Both ends round to 1.645. The prime product through one hundred gives about 1.642 and through one thousand about 1.645. Inverting the product gives the limiting fraction of declarations with no trip. An omitted prime can only require a trip if it also requires a notice.

**The musicians’ ruler.** The weight for Three in Chapters 5 and 11 can be checked even if the printer’s figures have gone missing. Five triplings make 243, just short of eight doublings, so one tripling is a little less than 8/5 of a doubling. Twelve triplings give 531,441, a little above nineteen doublings. So one tripling is a little more than 19/12. The interval contains the printed 1.585.

## The price list

For Chapter 10, the record holders up to seventy-two are 1, 2, 4, 6, 12, 24, 36, 48 and 60. The test is strict. A tie leaves the record with the smaller number. Counting choices says nothing about the popularity of each choice. Kit was sensible to keep the sales book.

The first twenty entries in Bess’s list in Chapter 11 are 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 25, 27, 30, 32 and 36. You can check the method with a pencil and three paper clips on the edge of one sheet. These are often called *Hamming numbers*. In computer science the technique is a merge of ordered sequences.

Here is another way to check Esme’s bill. Allow no fives. For each possible count of threes, begin with that power of three and keep doubling until you pass a thousand. You’ll write down 40 entries. Now allow exactly one five, which leaves room for a product of twos and threes up to two hundred. Continue in the same way.

<img src="images/account19-2.png" width="460" alt="Fives used, Room left for twos and threes, Entries. 0, 1000, 40. 1, 200, 25. 2, 40, 14. 3, 8, 6. 4, 1, 1">

## The musical accounts

The customers in Chapter 13 ask for just intervals. Four pure fifths followed by a descent of two octaves multiply the original frequency by 81/64. A pure major third multiplies it by 5/4, or 80/64. The ratio between the two answers is 81/80. That’s the syntonic comma.

The gap between twelve pure fifths and seven octaves is a *different* small interval, the Pythagorean comma. Ada’s numbers give its ratio directly, 531,441 over 524,288. To reproduce her compromise on a calculator, take two to the power of seven twelfths for a tempered fifth and two to the power of four twelfths for a tempered major third. Multiply each answer by eighty to get the rates in Chapter 14.

Kit’s journey illustrates *arbitrage*. With those three exact offers, no fees and no limit on the quantities, the route yields a profit of one part in eighty. The changed board is the most important piece of the story for anyone thinking of going into the business.

## Why the ones count the twos

This is the trick from Chapter 15. It uses the same schoolroom method for counting twos in a factorial that we know as Legendre’s formula.

Say there are six colors on each side. To count the twos in twelve factorial we took six from the even numbers, three more from the multiples of four, and one from Eight. Look at the last two figures. Three and one are exactly the calculation we’d do for six factorial.

There’s a reason. Take a single two out of each of the numbers 2, 4, 6, 8, 10 and 12. What remains of them is 1, 2, 3, 4, 5 and 6. The odd numbers on the original list never had any twos to begin with.

So twelve factorial contains six twos **plus all the twos in six factorial**. When we divide by six factorial twice, the first division leaves six twos. The second division takes away as many twos as there are in six factorial. That leaves six less three less one. Two.

Try thirteen colors on each side. After the first division you have thirteen twos. To do the second division, keep halving thirteen, dropping the remainders. Take away six, then three, then one. You’re left with three.

Here’s what happens to thirteen actual buttons if you bundle them that way.

<img src="images/account19-3.png" width="460" alt="Start with, Make pairs, Loose. 13 buttons, 6, 1. 6 pairs, 3, 0. 3 fours, 1, 1. 1 eight, 0, 1">

Every time you tie two bundles together, the number of separate things on the table drops by one. Six ties, three ties and one tie. What’s left at the end? One eight, one four and one single. Precisely the three ones in the binary reading **1101**. Read the Loose column from the bottom up.

This argument works for any number on a side. It’s a special case of Kummer’s theorem about prime factors of binomial coefficients. In the present case each one in the binary count produces a carry when you add that count to itself.

## The books on the desk

Bess could obtain a reading on the sevens wheel from a packing slip alone. Begin at one. For each stroke multiply your present reading by the prime at the head of its column and discard full sevens. You get the same result as if you had waited to discard them at the end. If you’ve thrown away a whole seven, multiplying it by a whole number can only give you more whole sevens.

For readers who prefer to dispense with the reverse index, here is a short way to decode a set of readings from Chapter 17.

Seventy-seven sits at zero on Seven and Eleven and one short of a full turn on Thirteen. To advance Thirteen by one without disturbing the other two, go *back* seventy-seven. For Seven, twice eleven times thirteen is 286, which is one short of forty-one sevens. For Eleven, four times seven times thirteen is 364, one past thirty-three elevens. The moves can be written down once for the lifetime of the machine.

<img src="images/account19-4.png" width="460" alt="Advance just this wheel, Change the count by. Seven, −286. Eleven, +364. Thirteen, −77">

Start at zero. Apply the appropriate change as many times as the reading on each wheel says. At the end throw away whole multiples of 1,001, adding them back if necessary to get a count between zero and a thousand.

Take the two packets of twenty. The readings were five, seven and one. Five lots of −286 give −1,430. Seven lots of 364 give 2,548. Add those and take off 77. That gives 1,041. Remove one full cycle of 1,001 and there are the forty articles we started with.

What if you want the packing mark? For a familiar product the merchant will often know it already. For a new total recovered from the wheels there may be real work left. In the Republic the cost of finding the factors could decide which book was worth keeping in the first place.

## A last look at the tile board

The square trick in Chapter 18 works for any whole side length of at least two. Remove one tile. The resulting rectangle has one side a unit shorter and the other a unit longer than the old side. This is the difference of two squares, with the smaller square a single tile.

When those new lengths are themselves awkward to factor the child has two smaller problems on her hands. The examination board chose its examples with some care.

---

[Series](README.md#the-spare-button) · ← [Two columns on the manifest](04-manifest.md) · [Back to the search](README.md#how-to-look-for-a-number-that-keeps-failing)
