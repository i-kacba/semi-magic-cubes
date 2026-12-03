\\ D=-3, norm of x+y*w for the two possible unit twists.
T = thueinit(x^3-3*x+1, 1);
v = thue(T, 1);
print(v);
print(Set(vector(#v,i,v[i][1]^2-v[i][1]*v[i][2]+v[i][2]^2)));
